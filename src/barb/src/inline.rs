//! Decides which calls to inline and how much code that may add. `normalize`
//! copies the bodies of most calls. [`bounded`] copies a single arm of the
//! callee.

use super::Assumed;
use super::recognised::Recognised;
use super::{
    Arm, Atom, Body, Bounds, ConstantView, Expr, ExprId, FnId, Operation, Program, copy, walk,
};
use rustc_hash::FxHashMap as HashMap;

/// Limits on the code that inlining may add. All but `max_depth` are in the
/// units of [`cost`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct InlineLimits {
    pub(crate) max_callee: usize,
    pub(crate) per_function: usize,
    pub(crate) total: usize,
    pub(crate) max_depth: usize,
    /// A definition of at most this cost is inlined even if its caller has used
    /// up `per_function`. Arithmetic on a word is an example, since copying it
    /// is cheaper than a call.
    pub(crate) small_callee: usize,
}

impl Default for InlineLimits {
    fn default() -> Self {
        Self {
            max_callee: 256,
            per_function: 4096,
            total: 1_048_576,
            max_depth: 32,
            small_callee: 24,
        }
    }
}

impl InlineLimits {
    /// Returns the limits for `program`.
    ///
    /// A large program could use up `total` early and leave no room for small
    /// helpers in later callers. So `max_callee` is lowered if `total` allows
    /// less than two helpers of that size per definition.
    pub(super) fn for_program(program: &Program) -> Self {
        let mut limits = Self::default();
        if program.functions().len() > limits.total / (2 * limits.max_callee) {
            limits.max_callee = 64;
        }
        limits
    }
}

/// The state of an inlining pass: the cost of each definition and what is left
/// of the limits.
pub(super) struct Inlining {
    /// Definitions whose calls aren't inlined, because that breaks every cycle
    /// of the call graph. A small known input can bound direct recursion.
    breakers: Vec<bool>,
    mutual: Vec<bool>,
    moved: Vec<Move>,
    costs: Vec<usize>,
    limits: InlineLimits,
    function_left: usize,
    total_left: usize,
    /// Definitions that call a loop. They may be moved to their only caller but
    /// aren't copied. Only [`Self::for_loops`] fills this in.
    enter_loops: Vec<bool>,
}

impl Inlining {
    pub(super) fn new(program: &Program, limits: InlineLimits) -> Option<Self> {
        if limits.total == 0
            || limits.per_function == 0
            || limits.max_callee == 0
            || limits.max_depth == 0
        {
            return None;
        }
        let graph = program.graph();
        let breakers = super::calls::breakers(&graph.calls);
        let mut mutual = vec![false; graph.calls.len()];
        for round in graph.rounds.iter().filter(|r| r.len() > 1) {
            for id in round {
                mutual[id.index()] = true;
            }
        }
        Some(Self {
            mutual,
            moved: moved(program, &graph.calls, &breakers),
            breakers,
            costs: program
                .functions()
                .iter()
                .map(|f| f.body().map_or(0, |body| cost(program, body)))
                .collect(),
            limits,
            function_left: 0,
            total_left: limits.total,
            enter_loops: vec![false; program.functions().len()],
        })
    }

    /// The state for inlining into loops after the program is simplified, when
    /// the cost of a helper no longer includes code that folds away. See
    /// [`Self::loops`].
    pub(super) fn for_loops(
        program: &Program,
        limits: InlineLimits,
        recognised: &Recognised,
    ) -> Option<Self> {
        let mut inlining = Self::new(program, limits)?;
        let breakers = &inlining.breakers;
        let enters = |(at, called): (usize, &Vec<FnId>)| {
            called.iter().any(|loops| {
                loops.index() != at && breakers[loops.index()] && !recognised.is_recognised(*loops)
            })
        };
        let enter_loops = program
            .graph()
            .calls
            .iter()
            .enumerate()
            .map(enters)
            .collect();
        inlining.enter_loops = enter_loops;
        Some(inlining)
    }

    /// Returns the definitions to inline into again: loops that call a small
    /// helper, and callers whose helper is called from nowhere else.
    ///
    /// The first pass counts code that later folds away. A float literal still
    /// counts as the conversion of its digits, for example. A loop can use up
    /// its limit on such code and keep a call to a helper that later simplifies
    /// to a few operations.
    ///
    /// Copies only go into a definition that compiles to a loop and doesn't
    /// call another loop. Other recursions make a call in each step anyway. In
    /// a nest of loops most of the time is spent in the inner one, so a copy in
    /// the outer loop saves little.
    ///
    /// A helper isn't copied if it calls itself, is recognized as an operation,
    /// or calls a loop. In the last case the helper is often the loop's only
    /// caller, and its arguments give the loop's bounds. With two copies the
    /// loop would have two callers, and range analysis would know less about
    /// it.
    pub(super) fn loops(&self, program: &Program, recognised: &Recognised) -> Vec<FnId> {
        let copied = |called: &FnId| {
            !self.breakers[called.index()]
                && !self.enter_loops[called.index()]
                && !recognised.is_recognised(*called)
                && program.function(*called).body().is_some()
                && self.costs[called.index()] <= self.limits.max_callee
        };
        let moved = |called: &FnId| {
            matches!(self.moved[called.index()], Move::IntoLoop)
                && self.costs[called.index()] <= self.limits.per_function
        };
        program
            .graph()
            .calls
            .iter()
            .enumerate()
            .map(|(at, called)| (FnId::at(at), called))
            .filter(|&(id, called)| {
                called.iter().any(moved)
                    || (called.iter().any(copied)
                        && !recognised.is_recognised(id)
                        && super::flow::tail_recursive(program, id)
                        && !self.enter_loops[id.index()])
            })
            .map(|(id, _)| id)
            .collect()
    }

    pub(super) const fn begin_function(&mut self) {
        self.function_left = self.limits.per_function;
    }

    pub(super) fn breaks_cycle(&self, called: FnId) -> bool {
        self.breakers[called.index()]
    }

    /// Check room for every direct recursive call before copying the
    /// first one. Each copy still pays the usual charge when inlined.
    pub(super) fn can_unfold(&self, called: FnId, depth: usize, calls: usize) -> bool {
        let at = called.index();
        !self.mutual[at]
            && calls <= self.limits.max_depth.saturating_sub(depth)
            && self.costs[at] <= self.limits.max_callee
            && self.costs[at].saturating_mul(calls) <= self.function_left.min(self.total_left)
    }

    /// Expanding a walk can copy a helper once per step. Allow all extra
    /// copies together the budget of one inlined function.
    pub(super) fn fits_helpers(
        &self,
        program: &Program,
        recognised: &Recognised,
        copies: impl Iterator<Item = Body>,
    ) -> bool {
        let mut left = self.limits.max_callee;
        for id in copies.flat_map(|body| walk::within(program, body)) {
            if let Expr::Call(f, _) = program.expr(id)
                && !self.breaks_cycle(f)
                && !recognised.is_recognised(f)
                && self.costs[f.index()] <= self.limits.max_callee
            {
                let Some(rest) = left.checked_sub(self.costs[f.index()]) else {
                    return false;
                };
                left = rest;
            }
        }
        true
    }

    /// Returns the body of `called` if it may be inlined, and charges its cost
    /// to the limits. The caller must check that `called` isn't recognized and
    /// doesn't break a cycle.
    pub(super) fn callee(&mut self, program: &Program, called: FnId, depth: usize) -> Option<Body> {
        let movement = &mut self.moved[called.index()];
        let copied = matches!(movement, Move::No);
        if depth >= self.limits.max_depth || (copied && self.enter_loops[called.index()]) {
            return None;
        }
        if matches!(movement, Move::Cycle) {
            *movement = Move::No;
            return program.function(called).body();
        }
        let cost = self.costs[called.index()];
        if (cost > self.limits.max_callee && copied)
            || (cost > self.function_left
                && cost > self.limits.small_callee + field_allowance(program, called))
            || cost > self.total_left
        {
            return None;
        }
        let body = program.function(called).body()?;
        *movement = Move::No;
        self.function_left = self.function_left.saturating_sub(cost);
        self.total_left -= cost;
        Some(body)
    }
}

enum Move {
    No,
    /// A helper that is only called once, by a loop. Range analysis knows the
    /// bounds of the loop's counter at that call.
    ///
    /// Moving the helper copies nothing, so `max_callee` doesn't apply, but the
    /// other limits do.
    IntoLoop,
    /// A helper that is only called once, by a definition that it calls back.
    /// It is moved whatever its cost.
    Cycle,
}

fn moved(program: &Program, calls: &[Vec<FnId>], breakers: &[bool]) -> Vec<Move> {
    let mut sites = vec![0usize; calls.len()];
    let mut caller = vec![None; calls.len()];
    for (at, called) in calls.iter().enumerate() {
        for callee in called {
            sites[callee.index()] += 1;
            caller[callee.index()] = Some(FnId::at(at));
        }
    }
    (0..calls.len())
        .map(|at| {
            let Some(from) = caller[at] else {
                return Move::No;
            };
            if sites[at] != 1 || breakers[at] || !breakers[from.index()] {
                Move::No
            } else if reaches(calls, FnId::at(at), from) {
                Move::Cycle
            } else if program.params(FnId::at(at)).is_empty() {
                Move::No
            } else {
                Move::IntoLoop
            }
        })
        .collect()
}

fn reaches(calls: &[Vec<FnId>], from: FnId, to: FnId) -> bool {
    let mut seen = vec![false; calls.len()];
    let mut pending = vec![from];
    while let Some(at) = pending.pop() {
        for &callee in &calls[at.index()] {
            if callee == to {
                return true;
            }
            if !seen[callee.index()] {
                seen[callee.index()] = true;
                pending.push(callee);
            }
        }
    }
    false
}

// Counts the bindings, expressions, arguments and arms that a copy of `body`
// can add. It may count too many, because a copied alias can disappear. It
// doesn't recurse, so a deep body can't overflow the compiler's stack.
pub(super) fn cost(program: &Program, body: Body) -> usize {
    let mut pending = vec![body];
    let mut cost = 0usize;
    while let Some(body) = pending.pop() {
        cost = cost.saturating_add(program.bindings(body.bindings).len());
        // A copy may need one extra expression for its tail.
        cost = cost.saturating_add(1);
        for id in program.expressions(body) {
            cost = cost.saturating_add(1);
            match program.expr(id) {
                Expr::Con(_, args) | Expr::Call(_, args) => cost = cost.saturating_add(args.len()),
                Expr::Match(_, arms) => {
                    cost = cost.saturating_add(arms.len());
                    pending.extend(program.arms(arms).iter().map(|a| a.body));
                }
                Expr::Atom(_) | Expr::Static(..) => {}
            }
        }
    }
    cost
}

/// Returns the extra cost to allow a call that passes or returns at least two
/// records.
///
/// Moving their fields can cost more than the computation. One record isn't
/// enough, because it is often a constant record of settings.
fn field_allowance(program: &Program, called: FnId) -> usize {
    let extra = |ty| match super::type_shape(program, ty) {
        super::TypeShape::Product { constructor } => {
            program.fields(constructor).len().saturating_sub(1)
        }
        _ => 0,
    };
    let mut fields = program
        .params(called)
        .iter()
        .copied()
        .chain([program.function(called).result])
        .map(extra)
        .filter(|&n| n > 0);
    let (Some(first), Some(second)) = (fields.next(), fields.next()) else {
        return 0;
    };
    // Allow a binding, an expression and an operand for each extra field.
    3 * (first + second + fields.sum::<usize>())
}

// A definition that compares two numbers and matches on the result. The ranges
// of the arguments at one call can decide which arm runs, even if the ranges
// over all calls can't. A large definition can then be replaced by one small
// arm.
struct Guard {
    test: Operation,
    inputs: [Atom; 2],
    constants: Vec<Bounds>,
    arms: [Arm; 2],
    costs: [Option<usize>; 2],
}

impl Guard {
    fn of(p: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = p.function(id).body()?;
        let (comparison, prefix) = p.bindings(body.bindings).split_last()?;
        let (cmp, args) = p.expr(*comparison).call()?;
        let test @ (Operation::LessThan { .. } | Operation::Equals { .. }) =
            recognised.operation(cmp)?
        else {
            return None;
        };
        let (on, arms) = p.expr(body.tail).matched()?;
        if on.0.index() != p.params(id).len() + prefix.len() {
            return None;
        }
        // Only constants may come before the comparison. The chosen arm can
        // still read them and the result of the comparison.
        let constants = prefix
            .iter()
            .map(|&id| constant_bound(p, id))
            .collect::<Option<Vec<_>>>()?;
        let arms: [Arm; 2] = p.arms(arms).try_into().ok()?;
        let costs = arms.map(|arm| {
            if walk::within(p, arm.body).any(|e| matches!(p.expr(e), Expr::Match(..))) {
                return None;
            }
            Some(cost(p, arm.body).saturating_add(2 * (prefix.len() + 2)))
        });
        Some(Self {
            test,
            inputs: p.atoms(args).try_into().ok()?,
            constants,
            arms,
            costs,
        })
    }

    fn selected(&self, args: &[Bounds]) -> Option<usize> {
        let range = |a: Atom| args.iter().chain(&self.constants).nth(a.0.index()).copied();
        let [Some(a), Some(b)] = self.inputs.map(range) else {
            return None;
        };
        let below = a.high.is_some_and(|hi| hi < b.low);
        let ctor = match self.test {
            Operation::LessThan { yes, .. } if below => yes,
            Operation::LessThan { no, .. } if b.high.is_some_and(|hi| hi <= a.low) => no,
            Operation::Equals { no, .. } if below || b.high.is_some_and(|hi| hi < a.low) => no,
            Operation::Equals { yes, .. } if a == b && a.high == Some(a.low) => yes,
            _ => return None,
        };
        self.arms.iter().position(|arm| arm.ctor == ctor)
    }
}

fn constant_bound(p: &Program, id: ExprId) -> Option<Bounds> {
    let value = p.expr(id).constant()?;
    let ConstantView::Natural(n) = p.constant(value).view() else {
        return None;
    };
    Some(Bounds::at(n.try_u64().ok()?))
}

fn expansion(
    p: &Program,
    ranges: &[Vec<Bounds>],
    guards: &HashMap<FnId, Guard>,
    site: ExprId,
) -> Option<(Arm, usize)> {
    let (f, _) = p.expr(site).call()?;
    let guard = guards.get(&f)?;
    let args = ranges.get(site.index())?;
    if args.len() != p.params(f).len() {
        return None;
    }
    let at = guard.selected(args)?;
    Some((guard.arms[at], guard.costs[at]?))
}

/// Replaces calls of a [`Guard`] with the arm that runs, if the arm has no
/// match of its own. Recursive definitions are left alone so that they can be
/// compiled to loops and recognized.
pub(super) fn bounded(p: &mut Program, assumed: &Assumed) {
    let recognised = p.recognised();
    let Some((guards, callers)) = candidates(p, &recognised) else {
        return;
    };
    let ranges = super::ranges::for_inlining(p, &recognised, assumed, &callers);
    rewrite_calls(p, &recognised, &ranges, &guards, &callers);
}

fn rewrite_calls(
    p: &mut Program,
    recognised: &Recognised,
    ranges: &[Vec<Bounds>],
    guards: &HashMap<FnId, Guard>,
    callers: &[usize],
) {
    let limits = InlineLimits::for_program(p);
    let mut total = limits.total;
    let functions = callers
        .iter()
        .copied()
        .map(FnId::at)
        .filter(|&id| !recognised.is_recognised(id));
    let changed = p.rewrite_bodies(functions, |p, id, body| {
        let mut left = limits.per_function.min(total);
        let sites: HashMap<_, _> = walk::within(p, body)
            .filter_map(|site| {
                let (arm, size) = expansion(p, ranges, guards, site)?;
                if size > limits.max_callee.min(left) {
                    return None;
                }
                left -= size;
                total -= size;
                Some((site, arm))
            })
            .collect();
        (!sites.is_empty()).then(|| expand(p, id, body, &sites))
    });
    if changed {
        p.redefined();
    }
}

fn candidates(p: &Program, recognised: &Recognised) -> Option<(HashMap<FnId, Guard>, Vec<usize>)> {
    let mut guards: HashMap<_, _> = (0..p.functions().len())
        .map(FnId::at)
        .filter_map(|id| Some((id, Guard::of(p, recognised, id)?)))
        .collect();
    if guards.is_empty() {
        return None;
    }
    let graph = p.graph();
    let recursive = graph.recursive();
    let mut sites = vec![0usize; p.functions().len()];
    for callee in graph.calls.iter().flatten() {
        sites[callee.index()] += 1;
    }
    guards.retain(|id, _| sites[id.index()] > 1 && !recursive[id.index()]);
    if guards.is_empty() {
        return None;
    }
    let callers: Vec<_> = graph
        .calls
        .iter()
        .enumerate()
        .filter(|(_, calls)| calls.iter().any(|f| guards.contains_key(f)))
        .map(|(at, _)| at)
        .collect();
    Some((guards, callers))
}

fn expand(p: &mut Program, id: FnId, body: Body, sites: &HashMap<ExprId, Arm>) -> Body {
    let n = p.params(id).len();
    let locals = (0..n).map(Atom::at).collect();
    copy::body(
        p,
        body,
        locals,
        n,
        Some(&mut |p, scope, site, expr| {
            let (Some(arm), Expr::Call(f, args)) = (sites.get(&site), expr) else {
                return expr;
            };
            let mut locals = p.atoms(args).to_vec();
            let callee = p.function(f).body().expect("a guarded definition");
            let prefix = p.bindings(callee.bindings);
            let prefix = prefix[..prefix.len() - 1].to_vec();
            for id in prefix {
                locals.push(scope.push(p, p.expr(id)));
            }
            locals.push(scope.push(p, Expr::Con(arm.ctor, super::Range::default())));
            Expr::Atom(copy::into(p, arm.body, locals, scope, None))
        }),
    )
}
