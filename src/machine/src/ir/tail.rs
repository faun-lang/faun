//! Turns calls in tail position into exits. Enter through [`made_exits`].
//!
//! A call is in tail position if it ends a region and the region's exit passes
//! its results on unchanged, through each enclosing branch or loop, to a
//! return. As an exit, a call has nothing of its caller to run after it. A
//! target can release the caller's frame before it enters the function, so a
//! chain of such calls uses one frame, however long it is.
//!
//! A call stays a call if its caller has work left to do. The caller may have
//! to release a claim that it passed to a borrowed parameter, or a region that
//! the call reads. It may have lent the function a slot of its own frame. The
//! call also stays if the function and its caller return different classes.
//!
//! Within a cycle of such calls, the claim never prevents this, because
//! `ownership` makes the parameter owned.

use rustc_hash::FxHashMap as HashMap;

use super::ownership::{Addresses, Borrows, OwnedParameters, held_by_address, managed};
use super::region::Plan;
use super::{
    At, Class, Exit, Function, FunctionId, Op, Program, Range, RegionId, Returns, Slot, Terminator,
    ValueId,
};

/// Rewrites each call in tail position as an exit, if the caller has no work
/// left after it. `owned` says which parameters each function owns.
pub(super) fn made_exits(source: &Program, owned: &OwnedParameters, plan: &Plan) -> Program {
    let lent = Lent::of(source, owned, &Borrows::of(source, owned));
    let addresses = Addresses::of(source);
    let refusals = Refusals {
        owned,
        plan,
        lent: &lent,
        addresses: &addresses,
    };
    let found = sites(source)
        .into_iter()
        .filter(|site| !plan.is_region_function(site.caller) && can_become(source, site, refusals))
        .collect();
    rewritten(source, found)
}

/// Finds the calls in tail position that could become exits. The function
/// called must have a body, and must return the same classes as its caller or
/// never return. Calls in the entry don't qualify.
pub(super) fn sites(source: &Program) -> Vec<Site> {
    let mut finder = Finder {
        p: source,
        caller: source.entry(),
        found: Vec::new(),
    };
    for (caller, function) in source.functions.iter_enumerated() {
        if let Some(body) = function.body()
            && caller != source.entry()
        {
            finder.caller = caller;
            finder.region(body, Onward::default());
        }
    }
    finder.found
}

/// Finds the calls of [`sites`] that are on a cycle, by caller. The function
/// called then leads back to its caller through calls in tail position.
///
/// An endless chain of such calls must repeat a cycle. A chain outside every
/// cycle is no longer than the number of functions.
pub(super) fn cycles(source: &Program) -> HashMap<FunctionId, Vec<Site>> {
    let sites = sites(source);
    let mut calls = vec![Vec::new(); source.functions().len()];
    for site in &sites {
        calls[site.caller.index()].push(site.function);
    }
    let mut round_of = vec![0; calls.len()];
    for (at, round) in barb::rounds(&calls).iter().enumerate() {
        for function in round {
            round_of[function.index()] = at;
        }
    }
    let mut cycles: HashMap<FunctionId, Vec<Site>> = HashMap::default();
    for site in sites {
        if round_of[site.caller.index()] == round_of[site.function.index()] {
            cycles.entry(site.caller).or_default().push(site);
        }
    }
    cycles
}

/// Makes each call in `found` the exit of its region.
fn rewritten(source: &Program, found: Vec<Site>) -> Program {
    let mut made = source.clone();
    for Site {
        region,
        function,
        args,
        at,
        ..
    } in found
    {
        let ops = made.regions[region].ops;
        made.regions[region].ops = Range::of(ops.range().start, ops.len() - 1);
        made.regions[region].terminator = Some(Terminator {
            exit: Exit::TailCall(function),
            values: args,
            at,
        });
    }
    let bodies: Vec<_> = made.functions().iter().filter_map(Function::body).collect();
    for body in bodies {
        settle(&mut made, body);
    }
    made
}

/// A call that ends `region` and whose results `caller` returns.
pub(super) struct Site {
    pub(super) caller: FunctionId,
    pub(super) region: RegionId,
    pub(super) function: FunctionId,
    pub(super) args: Range,
    at: At,
}

/// Whether the values of a region's yield or break are exactly what its
/// function returns, in the same order.
#[derive(Clone, Copy, Default)]
struct Onward {
    yields: bool,
    breaks: bool,
}

impl Onward {
    const fn passes_on(self, exit: Exit) -> bool {
        match exit {
            Exit::Return => true,
            Exit::Yield => self.yields,
            Exit::Break => self.breaks,
            Exit::Continue | Exit::TailCall(_) => false,
        }
    }
}

struct Finder<'a> {
    p: &'a Program,
    caller: FunctionId,
    found: Vec<Site>,
}

impl Finder<'_> {
    fn region(&mut self, region: RegionId, onward: Onward) {
        let p = self.p;
        let terminator = p.region(region).terminator;
        let ends_with = |values: &[ValueId]| {
            terminator.is_some_and(|t| onward.passes_on(t.exit) && p.values(t.values) == values)
        };
        let count = p.ops(region).len();
        for (index, (op, results)) in p.walk(region).enumerate() {
            let last = index + 1 == count;
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let arms = Onward {
                        yields: last && ends_with(results),
                        breaks: onward.breaks,
                    };
                    self.region(then_region, arms);
                    self.region(else_region, arms);
                }
                Op::Loop { body, .. } => {
                    let rounds = Onward {
                        yields: false,
                        breaks: last && ends_with(results),
                    };
                    self.region(body, rounds);
                }
                Op::Call { function, .. } if last => {
                    let returned = match p.function(function).returns {
                        Returns::Never => terminator.is_none(),
                        Returns::Values(_) => ends_with(results),
                    };
                    if returned {
                        self.call(region, *op);
                    }
                }
                _ => {}
            }
        }
    }

    fn call(&mut self, region: RegionId, op: Op) {
        let Op::Call { function, args, at } = op else {
            unreachable!("only a call ends its caller");
        };
        let p = self.p;
        let callee = p.function(function);
        let returns = match (callee.returns, p.function(self.caller).returns) {
            (Returns::Never, _) => true,
            (Returns::Values(theirs), Returns::Values(mine)) => {
                p.signature(theirs) == p.signature(mine)
            }
            (Returns::Values(_), Returns::Never) => false,
        };
        if returns && callee.body().is_some() {
            self.found.push(Site {
                caller: self.caller,
                region,
                function,
                args,
                at,
            });
        }
    }
}

#[derive(Clone, Copy)]
struct Refusals<'a> {
    owned: &'a OwnedParameters,
    plan: &'a Plan,
    lent: &'a Lent,
    addresses: &'a Addresses,
}

/// Returns whether the caller of `site` has no work left after the call.
fn can_become(p: &Program, site: &Site, refusals: Refusals<'_>) -> bool {
    let Refusals {
        owned,
        plan,
        lent,
        addresses,
    } = refusals;
    !plan.is_region_function(site.function)
        && p.values(site.args)
            .iter()
            .zip(&owned[site.function])
            .all(|(&arg, &owned)| {
                !plan.roots.contains(&arg)
                    && !addresses.is_in_buffer(arg)
                    && p.class(arg) != Class::Frame(Slot::Own)
                    && (owned || !managed(p.class(arg)) || lent.is(arg))
            })
}

/// The values that a function's caller keeps alive until the function returns.
///
/// These are its borrowed parameters, what is read from them, the parameters of
/// loops that borrow them, and constants in the image. A tail call may pass
/// them to a borrowed parameter, because nothing has to be released after the
/// call.
pub(super) struct Lent(Vec<bool>);

impl Lent {
    pub(super) fn of(p: &Program, owned: &OwnedParameters, borrows: &Borrows) -> Self {
        let mut lent = Self::none(p);
        for (id, function) in p.functions.iter_enumerated() {
            if let Some(body) = function.body() {
                lent.infer(p, body, &owned[id], borrows);
            }
        }
        lent
    }

    pub(super) fn none(p: &Program) -> Self {
        Self(vec![false; p.values_count()])
    }

    /// Finds the lent values of a function's body. `owned` says which of its
    /// parameters the function owns.
    pub(super) fn infer(&mut self, p: &Program, body: RegionId, owned: &[bool], borrows: &Borrows) {
        for (&param, &owns) in p.values(p.region(body).params).iter().zip(owned) {
            self.0[param.index()] = !owns;
        }
        self.region(p, borrows, body);
    }

    pub(super) fn is(&self, value: ValueId) -> bool {
        self.0[value.index()]
    }

    fn region(&mut self, p: &Program, borrows: &Borrows, region: RegionId) {
        for (op, results) in p.walk(region) {
            match *op {
                Op::CellField { cell, .. } => {
                    self.0[results[0].index()] = self.is(cell);
                }
                Op::BufferField { buffer, .. } => {
                    // Reading a natural takes a claim, even from a borrowed
                    // buffer. If the function called only borrows the natural,
                    // the caller must release it after the call.
                    self.0[results[0].index()] =
                        held_by_address(p.class(results[0])) && self.is(buffer);
                }
                Op::BufferEmpty { .. } | Op::Known(_) => self.0[results[0].index()] = true,
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(p, borrows, then_region);
                    self.region(p, borrows, else_region);
                    self.branch(p, [then_region, else_region], results);
                }
                Op::Loop { initial, body } => {
                    self.carried(p, borrows, body, p.values(initial));
                    self.region(p, borrows, body);
                }
                _ => {}
            }
        }
    }

    /// Marks the lent parameters of a loop. The loop must borrow the parameter,
    /// and its first value must be lent. If a later round passes a value read
    /// from another parameter, that one must be lent too.
    fn carried(&mut self, p: &Program, borrows: &Borrows, body: RegionId, initial: &[ValueId]) {
        let params = p.values(p.region(body).params);
        let starts = initial.iter().zip(borrows.of_loop(body));
        let mut lent: Vec<bool> = starts
            .map(|(&start, borrowed)| borrowed && self.is(start))
            .collect();
        let mut settled = false;
        while !settled {
            settled = true;
            for &(into, from) in borrows.crossed(body) {
                if lent[into] && !lent[from] {
                    lent[into] = false;
                    settled = false;
                }
            }
        }
        for (&param, lent) in params.iter().zip(lent) {
            self.0[param.index()] = lent;
        }
    }

    /// A branch's result is lent if every arm that yields yields a lent value
    /// for it.
    fn branch(&mut self, p: &Program, arms: [RegionId; 2], results: &[ValueId]) {
        let yielded: Vec<&[ValueId]> = arms.into_iter().filter_map(|arm| p.yielded(arm)).collect();
        for (place, &result) in results.iter().enumerate() {
            self.0[result.index()] =
                !yielded.is_empty() && yielded.iter().all(|values| self.is(values[place]));
        }
    }
}

/// Removes the exit of each region that control no longer reaches the end of,
/// because every path through its last branch now leaves.
fn settle(p: &mut Program, region: RegionId) -> Transfers {
    let ops = p.regions[region].ops;
    let mut next = true;
    let mut breaks = false;
    for at in ops.range() {
        next = match p.ops[at] {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let then = settle(p, then_region);
                let otherwise = settle(p, else_region);
                breaks |= then.breaks || otherwise.breaks;
                then.yields || otherwise.yields
            }
            Op::Loop { body, .. } => settle(p, body).breaks,
            Op::Call { function, .. } => p.functions[function].returns != Returns::Never,
            _ => true,
        };
    }
    if !next {
        p.regions[region].terminator = None;
    }
    let exit = p.regions[region].terminator.map(|t| t.exit);
    Transfers {
        yields: exit == Some(Exit::Yield),
        breaks: breaks || exit == Some(Exit::Break),
    }
}

#[derive(Clone, Copy)]
struct Transfers {
    yields: bool,
    breaks: bool,
}
