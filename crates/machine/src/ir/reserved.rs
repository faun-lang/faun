//! Room for every element a counted loop adds, made once before it. Enter
//! through [`reserved`].
//!
//! A loop counting down to zero that puts one element on its list each
//! time round, as `List.range` and `List.repeat` do, asked every time
//! whether anything else held the buffer and whether it had room, and
//! copied the list to a larger buffer each time it ran out. The count says
//! how many elements are coming, so the buffer is made its own with room
//! for all of them before the loop, and each time round only writes one.
//!
//! Only elements holding no claims qualify: room never written then holds
//! nothing to give up, should the loop be left early.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Binary, Class, Exit, Function, Op, Program, RegionId, Relation, ShapeId, ValueId};

/// Which end of its list a loop writes at.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum End {
    Front,
    Back,
}

/// A loop whose parameter `count` is how many times it has yet to write one
/// element at `end` of the list its parameters from `sequence` hold: the
/// buffer, its start and its length.
#[derive(Clone, Copy)]
pub(super) struct Counted {
    pub(super) sequence: usize,
    pub(super) count: usize,
    pub(super) end: End,
    pub(super) shape: ShapeId,
}

#[derive(Default)]
pub(super) struct Reserved {
    pub(super) loops: HashMap<RegionId, Counted>,
    /// The buffer each such loop's write answers, which needs no asking.
    pub(super) written: HashSet<ValueId>,
}

pub(super) fn reserved(source: &Program, plain: &dyn Fn(ShapeId) -> bool) -> Reserved {
    let mut found = Reserved::default();
    for body in source.functions().iter().filter_map(Function::body) {
        for (op, _) in source.walk_within(body) {
            if let Op::Loop { body, .. } = *op
                && let Some((counted, written)) = counted(source, body)
                && plain(counted.shape)
            {
                found.loops.insert(body, counted);
                found.written.insert(written);
            }
        }
    }
    found
}

const fn nests(op: &Op) -> bool {
    matches!(op, Op::If { .. } | Op::Loop { .. })
}

/// Whether `op` only works out numbers, in any choice it makes: such a
/// choice writes no element and reads no list.
fn reckons(source: &Program, op: &Op) -> bool {
    match *op {
        Op::Constant { .. }
        | Op::Binary { .. }
        | Op::Compare { .. }
        | Op::Shift { .. }
        | Op::Convert { .. }
        | Op::Select { .. } => true,
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region].into_iter().all(|region| {
            let yields = source.region(region).terminator.map(|end| end.exit) == Some(Exit::Yield);
            yields && source.walk(region).all(|(op, _)| reckons(source, op))
        }),
        _ => false,
    }
}

/// The instructions of a region holding no region of its own, by result.
struct Flat<'a> {
    source: &'a Program,
    ops: Vec<(Op, &'a [ValueId])>,
}

impl<'a> Flat<'a> {
    fn of(source: &'a Program, region: RegionId) -> Option<Self> {
        let ops: Vec<_> = source
            .walk(region)
            .map(|(op, results)| (*op, results))
            .collect();
        let nested = |op: &Op| nests(op) && !reckons(source, op);
        (!ops.iter().any(|(op, _)| nested(op))).then_some(Self { source, ops })
    }

    fn wrote(&self, value: ValueId) -> Option<Op> {
        let wrote = |(_, results): &&(Op, &[ValueId])| results.contains(&value);
        self.ops.iter().find(wrote).map(|&(op, _)| op)
    }

    /// `value` read through any conversions written here.
    fn converted(&self, mut value: ValueId) -> ValueId {
        while let Some(Op::Convert { value: inner }) = self.wrote(value) {
            value = inner;
        }
        value
    }

    fn is_number(&self, value: ValueId, number: u64) -> bool {
        matches!(self.wrote(value), Some(Op::Constant { value }) if value == number)
    }

    /// Whether `value` is `of` with one added or taken away.
    fn steps(&self, value: ValueId, step: Binary, of: ValueId) -> bool {
        let Some(Op::Binary { op, left, right }) = self.wrote(self.converted(value)) else {
            return false;
        };
        let one_more = |from: ValueId, by: ValueId| from == of && self.is_number(by, 1);
        op == step && (one_more(left, right) || (step == Binary::Add && one_more(right, left)))
    }

    fn reads(&self, value: ValueId) -> usize {
        let source = self.source;
        let ops = self.ops.iter();
        ops.map(|(op, _)| source.operands(op).filter(|&read| read == value).count())
            .sum()
    }
}

/// The loop of `body` as a counted one, and the buffer its write answers.
///
/// The body asks last whether the count is zero. Where it is, the loop is
/// left; where it is not, one element is written to the list, which nothing
/// else in the loop reads, and the loop continues with one fewer to come.
fn counted(source: &Program, body: RegionId) -> Option<(Counted, ValueId)> {
    let params = source.values(source.region(body).params);
    let Countdown {
        asked,
        count,
        done,
        step,
    } = countdown(source, body)?;
    let leaves = |region: RegionId| source.region(region).terminator.map(|end| end.exit);
    if leaves(done) == Some(Exit::Continue) || leaves(step) != Some(Exit::Continue) {
        return None;
    }
    let next = source.outgoing(step);
    let (done, step) = (Flat::of(source, done)?, Flat::of(source, step)?);
    let (counted, written) = written(source, &step, params, count)?;
    let list = params[counted.sequence];
    let read_once = asked.reads(list) + done.reads(list) == 0 && step.reads(list) == 1;
    let at = counted.sequence;
    let carried = next[at] == written
        && step.wrote(next[at + 1]) == step.wrote(written)
        && step.steps(next[at + 2], Binary::Add, params[at + 2])
        && step.steps(next[count], Binary::Sub, params[count]);
    (read_once && carried).then_some((counted, written))
}

/// A loop body asking last whether its parameter `count` is zero: what it
/// does before asking, and the regions for where it is and is not.
struct Countdown<'a> {
    asked: Flat<'a>,
    count: usize,
    done: RegionId,
    step: RegionId,
}

fn countdown(source: &Program, body: RegionId) -> Option<Countdown<'_>> {
    let params = source.values(source.region(body).params);
    let ops = source.walk(body).map(|(op, results)| (*op, results));
    let mut asked = Flat {
        source,
        ops: ops.collect(),
    };
    let (
        Op::If {
            condition,
            then_region,
            else_region,
        },
        _,
    ) = asked.ops.pop()?
    else {
        return None;
    };
    if asked.ops.iter().any(|(op, _)| nests(op)) {
        return None;
    }
    let Some(Op::Compare {
        relation: Relation::Equal,
        left,
        right,
    }) = asked.wrote(condition)
    else {
        return None;
    };
    let count = params.iter().position(|&param| {
        (param == left && asked.is_number(right, 0)) || (param == right && asked.is_number(left, 0))
    })?;
    (source.class(params[count]) != Class::Natural).then_some(Countdown {
        asked,
        count,
        done: then_region,
        step: else_region,
    })
}

/// The one element `step` writes to a list three of `params` hold.
fn written(
    source: &Program,
    step: &Flat<'_>,
    params: &[ValueId],
    count: usize,
) -> Option<(Counted, ValueId)> {
    let mut writes = step.ops.iter().filter_map(|&(op, results)| {
        let (operands, shape, end) = match op {
            Op::BufferPush { operands, shape } => (operands, shape, End::Front),
            Op::BufferAppend { operands, shape } => (operands, shape, End::Back),
            _ => return None,
        };
        let list = &source.values(operands)[..3];
        let sequence = params.windows(3).position(|held| held == list)?;
        let counted = Counted {
            sequence,
            count,
            end,
            shape,
        };
        Some((counted, results[0]))
    });
    let write = writes.next()?;
    let apart = write.0.sequence > count || write.0.sequence + 2 < count;
    (writes.next().is_none() && apart).then_some(write)
}
