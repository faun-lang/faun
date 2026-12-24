//! A short function, written out where a loop calls it.
//!
//! A map's probe ends in its first round or two, so a loop that looks up a
//! key each round spends more on passing a list as three words, saving
//! registers and restoring them than on the probe. Barb copies helpers but
//! not loops: a loop with one caller learns there where it starts and how
//! far it goes, and with two it learns from neither. Lowered, it has learnt
//! that already.
//!
//! Barb prices a helper by all its arms. Lowering leaves out those that the
//! ranges of the arguments decide, which of the conversion of a number to a
//! float is all but one instruction, so more helpers are short here. Two
//! calls written out side by side also share what they work out alike.
//!
//! Only a function that calls no other is written out, and only where the
//! copies together stay small.

use super::model::Terminator;
use super::rewrite::{self, Pass, Rebuild};
use super::unread_params::reshapable;
use super::{Builder, Class, Exit, FunctionId, Op, Program, RegionId, Returns, ValueId};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

/// The most instructions a function that loops may have to be written out,
/// without its constants. Past that its rounds cost more than its call.
const MOST_LOOPING: usize = 32;

/// The most instructions one that does not loop may have.
const MOST_WRITTEN: usize = 128;

/// The most instructions the copies of one function may add.
const MOST_ADDED: usize = 256;

/// How often calls are written out: what calls only short functions calls
/// none once they are written out in it.
const DEPTH: usize = 2;

/// About how many instructions one that builds a list or a natural becomes.
const BUILDING: usize = 8;

/// `source` with short functions written out in the loops that call them, if
/// any is.
#[must_use]
pub(super) fn short_calls(source: &Program) -> Option<Program> {
    let mut written = write_out(source)?;
    for _ in 1..DEPTH {
        let Some(deeper) = write_out(&written) else {
            break;
        };
        written = deeper;
    }
    Some(written)
}

fn write_out(source: &Program) -> Option<Program> {
    let mut called: HashMap<FunctionId, Called> = HashMap::default();
    for call in repeated(Calls::of(source)) {
        let called = called.entry(call.function).or_default();
        match call.first {
            Some(first) if call.repeats => called.repeated.push(first),
            _ => called.others += 1,
        }
    }
    let mut sites = HashSet::default();
    for (id, called) in called {
        let Some(size) = written(source, id) else {
            continue;
        };
        // One copy takes the place of a function nothing else calls.
        let only = called.others == 0;
        if size * (called.repeated.len() - usize::from(only)) <= MOST_ADDED {
            sites.extend(called.repeated);
        }
    }
    if sites.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut WriteOut { sites }))
}

/// The calls of one function.
#[derive(Default)]
struct Called {
    /// Those made again and again, by the first value each answers.
    repeated: Vec<ValueId>,
    others: usize,
}

struct Call {
    caller: FunctionId,
    function: FunctionId,
    /// The first value it answers.
    first: Option<ValueId>,
    /// Whether it is made again and again.
    repeats: bool,
}

/// `calls`, where one made by a function that is called again and again is
/// made so too.
fn repeated(mut calls: Vec<Call>) -> Vec<Call> {
    let mut busy: HashSet<FunctionId> = HashSet::default();
    loop {
        let known = busy.len();
        for call in &mut calls {
            call.repeats |= busy.contains(&call.caller);
            if call.repeats {
                busy.insert(call.function);
            }
        }
        if busy.len() == known {
            return calls;
        }
    }
}

struct Calls<'a> {
    source: &'a Program,
    caller: FunctionId,
    found: Vec<Call>,
}

/// Whether another round of a loop may follow a region's yield or break.
#[derive(Clone, Copy, Default)]
struct Onward {
    yields: bool,
    breaks: bool,
}

impl<'a> Calls<'a> {
    fn of(source: &'a Program) -> Vec<Call> {
        let mut calls = Self {
            source,
            caller: source.entry(),
            found: Vec::new(),
        };
        for (id, function) in source.functions.iter_enumerated() {
            if let Some(body) = function.body() {
                calls.caller = id;
                calls.region(body, Onward::default());
            }
        }
        calls.found
    }

    fn call(&mut self, function: FunctionId, results: &[ValueId], repeats: bool) {
        self.found.push(Call {
            caller: self.caller,
            function,
            first: results.first().copied(),
            repeats,
        });
    }

    /// Finds the calls in `region`, answering whether it may start another
    /// round of the loop it is in. One on the way out of a loop is made
    /// once.
    fn region(&mut self, region: RegionId, onward: Onward) -> bool {
        let source = self.source;
        let exit = source.region(region).terminator.map(|end| end.exit);
        let mut turns = exit == Some(Exit::Continue);
        let mut later = match exit {
            Some(Exit::Continue) => true,
            Some(Exit::Yield) => onward.yields,
            Some(Exit::Break) => onward.breaks,
            Some(Exit::Return | Exit::TailCall(_)) | None => false,
        };
        if let Some(Exit::TailCall(function)) = exit {
            self.call(function, &[], false);
        }
        let ops: Vec<_> = source.walk(region).collect();
        for (op, results) in ops.into_iter().rev() {
            match *op {
                Op::Call { function, .. } => self.call(function, results, later),
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let yields = later;
                    for arm in [then_region, else_region] {
                        turns |= self.region(arm, Onward { yields, ..onward });
                    }
                    later |= turns;
                }
                Op::Loop { body, .. } => {
                    let (yields, breaks) = (false, later);
                    self.region(body, Onward { yields, breaks });
                }
                _ => {}
            }
        }
        turns
    }
}

/// About how many instructions the function `id` becomes, if it can be
/// written out: it is short, calls nothing, and returns only where it ends or
/// from the loop it ends in.
fn written(source: &Program, id: FunctionId) -> Option<usize> {
    let function = source.function(id);
    let body = function.body()?;
    let ops = || source.walk_within(body);
    let counted = ops().filter(|(op, _)| !matches!(op, Op::Constant { .. }));
    let loops = ops().any(|(op, _)| matches!(op, Op::Loop { .. }));
    let calls = ops().any(|(op, _)| matches!(op, Op::Call { .. }));
    (matches!(function.returns, Returns::Values(_))
        && reshapable(source, id)
        && !calls
        && counted.count() <= if loops { MOST_LOOPING } else { MOST_WRITTEN }
        && ends(source, body))
    .then(|| ops().map(|(op, results)| cost(source, op, results)).sum())
}

fn cost(source: &Program, op: &Op, results: &[ValueId]) -> usize {
    match op {
        Op::Constant { .. } => 0,
        Op::If { .. } | Op::Loop { .. } => 1,
        _ if results.iter().any(|&result| builds(source.class(result))) => BUILDING,
        _ => 1,
    }
}

const fn builds(class: Class) -> bool {
    matches!(class, Class::Natural | Class::Buffer(_) | Class::Cell(_))
}

/// Whether `region`, which a function ends in, returns only at its end.
fn ends(source: &Program, region: RegionId) -> bool {
    let ops: Vec<_> = source.walk(region).map(|(op, _)| *op).collect();
    let within = |ops: &[Op]| ops.iter().all(|&op| !leaves(source, op, false));
    if let Some(terminator) = source.region(region).terminator {
        return terminator.exit == Exit::Return && within(&ops);
    }
    let Some((&last, ops)) = ops.split_last() else {
        return false;
    };
    within(ops)
        && match last {
            Op::If {
                then_region,
                else_region,
                ..
            } => ends(source, then_region) && ends(source, else_region),
            Op::Loop { body, .. } => source.walk(body).all(|(&op, _)| !leaves(source, op, true)),
            _ => false,
        }
}

/// Whether `op` returns from a region within it, but for one of the loop it
/// is in where that `may` return.
fn leaves(source: &Program, op: Op, may: bool) -> bool {
    let region = |region: RegionId, may: bool| {
        source
            .region(region)
            .terminator
            .is_some_and(|terminator| match terminator.exit {
                Exit::Return => !may,
                Exit::TailCall(_) => true,
                Exit::Yield | Exit::Continue | Exit::Break => false,
            })
            || source.walk(region).any(|(&op, _)| leaves(source, op, may))
    };
    match op {
        Op::If {
            then_region,
            else_region,
            ..
        } => region(then_region, may) || region(else_region, may),
        Op::Loop { body, .. } => region(body, false),
        _ => false,
    }
}

struct WriteOut {
    /// The first value of each call written out.
    sites: HashSet<ValueId>,
}

impl Pass for WriteOut {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Call { function, args, .. } = op else {
            return false;
        };
        if !results
            .first()
            .is_some_and(|first| self.sites.contains(first))
        {
            return false;
        }
        let source = rebuild.source();
        let callee = source.function(function);
        let body = callee.body().expect("a function written out");
        let params = source.values(source.region(body).params);
        let args = converted(rebuild, b, &rebuild.args(args), params);
        let returns = source.signature(callee.returns.classes());
        let answered = ended(rebuild, b, (body, &args), returns);
        rebuild.stand(results, &answered);
        true
    }
}

/// `values` held as `params` are.
fn converted(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    values: &[ValueId],
    params: &[ValueId],
) -> Vec<ValueId> {
    let classes = params.iter().map(|&param| rebuild.source().class(param));
    values
        .iter()
        .zip(classes)
        .map(|(&value, class)| {
            if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            }
        })
        .collect()
}

/// Writes `region`, which a function ends in, answering what it returns.
fn ended(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    (region, args): (RegionId, &[ValueId]),
    returns: &[Class],
) -> Vec<ValueId> {
    let source = rebuild.source();
    rebuild.stand(source.values(source.region(region).params), args);
    let ops: Vec<_> = source.walk(region).collect();
    let copy = |b: &mut Builder, ops: &[(&Op, &[ValueId])]| {
        for &(&op, results) in ops {
            rebuild.copy(b, op, results, &mut Broken);
        }
    };
    if let Some(terminator) = source.region(region).terminator {
        copy(b, &ops);
        return rebuild.args(terminator.values);
    }
    let (&(&last, _), ops) = ops.split_last().expect("a region ends");
    copy(b, ops);
    match last {
        Op::If {
            condition,
            then_region,
            else_region,
        } => {
            let [then, otherwise] = [then_region, else_region].map(|region| {
                move |b: &mut Builder| {
                    let answered = ended(rebuild, b, (region, &[]), returns);
                    b.yield_(&answered);
                }
            });
            b.if_(rebuild.value(condition), returns, then, otherwise)
        }
        Op::Loop { initial, body } => {
            let params = source.values(source.region(body).params);
            let initial = converted(rebuild, b, &rebuild.args(initial), params);
            let carried = rebuild.carried(b, body, &initial);
            b.loop_carrying(&carried, &initial, returns, |b, params| {
                rebuild.region(b, body, params, &mut Broken);
            })
        }
        _ => unreachable!("a function ends in a return, a branch or a loop"),
    }
}

/// Leaves the loop a function ends in where the function returned from it.
struct Broken;

impl Pass for Broken {
    fn op(&mut self, _: &Rebuild<'_>, _: &mut Builder, _: Op, _: &[ValueId]) -> bool {
        false
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if terminator.exit != Exit::Return {
            return false;
        }
        b.break_(&rebuild.args(terminator.values));
        true
    }
}
