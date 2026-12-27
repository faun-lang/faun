//! Inlines short functions into the loops that call them.
//!
//! The probe of a map usually ends in its first round or two. A loop that looks
//! up a key each round then spends more time on the call than on the probe: it
//! passes the list as three words, and saves and restores registers. Barb
//! inlines helpers, but not those with loops. It specializes a loop that has
//! one caller to its start and end, and a loop with two callers to neither.
//! After lowering, that has already happened.
//!
//! More helpers are short here than in Barb, which prices a helper by all its
//! arms. Lowering drops the arms that the ranges of the arguments rule out.
//! Converting a number to a float, for example, can then be a single
//! instruction. Two calls inlined next to each other can also share their
//! common work.
//!
//! A function is inlined only if it calls no other function and its copies
//! together stay small.

use super::calls::{Calls, Purpose};
use super::model::Terminator;
use super::rewrite::{self, Pass, Rebuild};
use super::unread_params::reshapable;
use super::{Builder, Class, Exit, FunctionId, Op, Program, RegionId, Returns, ValueId};
use rustc_hash::FxHashSet as HashSet;

/// The most instructions of an inlined function that loops, without constants.
/// In a longer one, the rounds cost more than the call.
const MOST_LOOPING: usize = 32;

/// The most instructions of an inlined function that doesn't loop.
const MOST_WRITTEN: usize = 128;

/// The most instructions that all copies of one function can add.
const MOST_ADDED: usize = 256;

/// The number of times to run the pass. Once short functions are inlined into a
/// caller, it calls nothing and can be inlined itself.
const DEPTH: usize = 2;

/// The approximate number of instructions that an operation becomes if its
/// result is a list, a cell or a natural.
const BUILDING: usize = 8;

/// Returns `source` with short functions inlined into the loops that call them,
/// or `None` if there are none.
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
    let calls = Calls::of(source, Purpose::Inline);
    let sites = || calls.iter().flat_map(|row| &row.sites);
    let mut copies = vec![0_usize; calls.len()];
    let mut kept = vec![false; calls.len()];
    for site in sites() {
        if site.repeats && site.first.is_some() {
            copies[site.function.index()] += 1;
        } else {
            kept[site.function.index()] = true;
        }
    }
    for id in source.functions.ids() {
        let count = &mut copies[id.index()];
        if *count != 0 {
            // If nothing else calls the function, one copy replaces it.
            let added = *count - usize::from(!kept[id.index()]);
            if written(source, id).is_none_or(|size| size * added > MOST_ADDED) {
                *count = 0;
            }
        }
    }
    let sites: HashSet<_> = sites()
        .filter(|site| site.repeats && copies[site.function.index()] != 0)
        .filter_map(|site| site.first)
        .collect();
    (!sites.is_empty()).then(|| rewrite::rebuild(source, &mut WriteOut { sites }))
}

/// Returns the approximate size of the function `id`, or `None` if it can't be
/// inlined. It must be short, call nothing, and return only at its end or from
/// the loop that it ends in.
fn written(source: &Program, id: FunctionId) -> Option<usize> {
    let function = source.function(id);
    let body = function.body()?;
    if !matches!(function.returns, Returns::Values(_)) || !reshapable(source, id) {
        return None;
    }
    let mut limit = MOST_WRITTEN;
    let mut size = 0;
    let mut count = 0;
    for (op, results) in source.walk_within(body) {
        match op {
            Op::Call { .. } => return None,
            Op::Loop { .. } => limit = MOST_LOOPING,
            Op::Constant { .. } => continue,
            _ => {}
        }
        count += 1;
        if count > limit {
            return None;
        }
        size += cost(source, op, results);
    }
    ends(source, body).then_some(size)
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

/// Returns whether `region`, the last of a function, returns only at its end or
/// from the loop that it ends in.
fn ends(source: &Program, region: RegionId) -> bool {
    let ops = source.ops(region);
    let within = |ops: &[Op]| ops.iter().all(|&op| !leaves(source, op, false));
    if let Some(terminator) = source.region(region).terminator {
        return terminator.exit == Exit::Return && within(ops);
    }
    let Some((&last, ops)) = ops.split_last() else {
        return false;
    };
    within(ops)
        && match last {
            branch @ Op::If { .. } => branch.regions().all(|arm| ends(source, arm)),
            Op::Loop { body, .. } => {
                // One that never returns ends its caller too, which goes on
                // past the call.
                source.has_exit(body, Exit::Return)
                    && source.walk(body).all(|(&op, _)| !leaves(source, op, true))
            }
            _ => false,
        }
}

/// Returns whether a region inside `op` returns. If `may` is true, returns that
/// belong to the current loop don't count. Tail calls always do.
fn leaves(source: &Program, op: Op, may: bool) -> bool {
    let may = may && !matches!(op, Op::Loop { .. });
    op.regions().any(|region| {
        source
            .region(region)
            .terminator
            .is_some_and(|terminator| match terminator.exit {
                Exit::Return => !may,
                Exit::TailCall(_) => true,
                Exit::Yield | Exit::Continue | Exit::Break => false,
            })
            || source.walk(region).any(|(&op, _)| leaves(source, op, may))
    })
}

struct WriteOut {
    /// The first result of each call to inline.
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
        let params = source.params(body);
        let args = rebuild.args_as(b, args, params);
        let returns = source.signature(callee.returns.classes());
        let answered = ended(rebuild, b, (body, &args), returns);
        rebuild.stand(results, &answered);
        true
    }
}

/// Copies `region`, the last of a function, and returns the values it returns.
fn ended(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    (region, args): (RegionId, &[ValueId]),
    returns: &[Class],
) -> Vec<ValueId> {
    let source = rebuild.source();
    rebuild.stand(source.params(region), args);
    let mut ops = source.walk(region);
    let end = source.region(region).terminator;
    let last = end
        .is_none()
        .then(|| ops.next_back().expect("a region ends").0);
    for (&op, results) in ops {
        rebuild.copy(b, op, results, &mut Broken);
    }
    if let Some(terminator) = end {
        return rebuild.args(terminator.values);
    }
    match *last.expect("a final operation") {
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
            let initial = rebuild.args(initial);
            b.loop_at(&rebuild.held(body), &initial, returns, |b, params| {
                rebuild.region(b, body, params, &mut Broken);
            })
        }
        _ => unreachable!("a function ends in a return, a branch or a loop"),
    }
}

/// Turns a return from the loop at the end of an inlined function into a break.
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
