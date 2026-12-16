//! Room for every element a counted loop or straight run adds. Enter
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
    pub(super) prefix: u8,
    // Room for a bounded concatenation around the result, including its prefix.
    pub(super) minimum: u8,
}

#[derive(Default)]
pub(super) struct Reserved {
    /// Consecutive appends, keyed by the first result buffer.
    pub(super) batches: HashMap<ValueId, u8>,
    pub(super) loops: HashMap<RegionId, Counted>,
    /// The buffer each such loop's write answers, which needs no asking.
    pub(super) written: HashSet<ValueId>,
    // Which part of a concatenation can supply its destination.
    pub(super) pieces: HashMap<ValueId, (RegionId, usize)>,
    // A successful transfer consumes the immediately following release.
    pub(super) transferred: std::cell::Cell<Option<ValueId>>,
    fronts: HashMap<ValueId, RegionId>,
    // Only entries for which lowering actually provided fresh front room.
    pub(super) prefixed: std::cell::RefCell<HashSet<RegionId>>,
}

pub(super) fn reserved(
    source: &Program,
    plain: impl Fn(ShapeId) -> bool,
    batches: bool,
) -> Reserved {
    let mut found = Reserved::default();
    for body in source.functions().iter().filter_map(Function::body) {
        let mut builders = HashMap::default();
        for (op, results) in source.walk_within(body) {
            if let Op::Loop { body, .. } = *op
                && let Some((counted, written)) = counted(source, body)
                && plain(counted.shape)
            {
                found.loops.insert(body, counted);
                found.written.insert(written);
                if batches && counted.end == End::Back {
                    for &result in results {
                        if matches!(source.class(result), Class::Buffer(_)) {
                            builders.insert(result, (body, 0u8));
                        }
                    }
                }
            } else if let Op::BufferPush { operands, .. } = *op
                && let Some(&(origin, before)) = builders.get(&source.values(operands)[0])
            {
                // A placement hint only. Check the actual chain separately
                // before letting a push spend a reserved slot.
                let count = before.saturating_add(1);
                let builder = found.loops.get_mut(&origin).expect("a counted loop");
                builder.prefix = builder.prefix.max(count);
                builders.insert(results[0], (origin, count));
            }
        }
    }
    // Forest scratch buffers and arena cells have their own growth rules.
    if batches {
        found.fronts(source);
        found.batches(source, plain);
    }
    found
}

impl Reserved {
    pub(super) fn front(&self, result: ValueId) -> bool {
        self.fronts
            .get(&result)
            .is_some_and(|body| self.prefixed.borrow().contains(body))
    }

    // A push consumes one slot only if it takes the exact buffer and start
    // returned by a fresh builder. Stay in one region, so no nested loop
    // can spend the same slot more than once.
    fn fronts(&mut self, p: &Program) {
        if self.loops.is_empty() {
            return;
        }
        let uses = p.use_counts();
        for region in p.regions.ids() {
            let mut room = HashMap::default();
            let mut walk = p.walk(region).peekable();
            while let Some((&op, results)) = walk.next() {
                if let Op::Loop { body, .. } = op
                    && let Some(c) = self.loops.get(&body)
                    && c.end == End::Back
                    && results.len() == 2
                    && returns_builder(p, body, c.sequence)
                {
                    room.insert(results[0], (results[1], body, c.prefix));
                } else if let Op::BufferPush { operands, shape } = op {
                    let args = p.values(operands);
                    if let Some(&(start, body, left)) = room.get(&args[0])
                        && left > 0
                        && args[1] == start
                        && self.loops[&body].shape == shape
                        && uses[args[0].index()] == 1
                    {
                        self.fronts.insert(results[0], body);
                        room.insert(results[0], (results[1], body, left - 1));
                    }
                } else if let Op::BufferConcat { .. } = op
                    && let Some((&Op::Release { value }, _)) = walk.peek().copied()
                    && let Some(&(start, body, 0)) = room.get(&value)
                    && uses[value.index()] == 2
                {
                    self.surround(p, op, results[0], body, [value, start]);
                }
            }
        }
    }

    // Reserve the whole result when the private slice will be at its final
    // offset. The other parts may follow it with variable lengths.
    fn surround(
        &mut self,
        p: &Program,
        op: Op,
        result: ValueId,
        body: RegionId,
        slice: [ValueId; 2],
    ) {
        let Op::BufferConcat {
            operands,
            shape,
            format,
        } = op
        else {
            return;
        };
        let counted = self.loops.get_mut(&body).expect("a counted loop");
        if shape == counted.shape
            && format.dynamic() == 0
            && let Some(limit) = format.short_limit()
            && let Some((piece, before)) = placement(p, p.values(operands), slice[0], slice[1])
            && let Some(offset) = counted.prefix.checked_add(before)
        {
            counted.prefix = offset;
            counted.minimum = limit;
            self.pieces.insert(result, (body, piece));
        }
    }
}

fn placement(
    p: &Program,
    parts: &[ValueId],
    buffer: ValueId,
    start: ValueId,
) -> Option<(usize, u8)> {
    let mut prefix = 0u8;
    for (index, part) in parts.chunks_exact(3).enumerate() {
        if part[0] == buffer {
            return (part[1] == start).then_some((index, prefix));
        }
        prefix = prefix.checked_add(u8::try_from(p.constant_value(part[2])?).ok()?)?;
    }
    None
}

fn returns_builder(p: &Program, body: RegionId, at: usize) -> bool {
    let Some(c) = countdown(p, body) else {
        return false;
    };
    let params = p.values(p.region(body).params);
    let Some((_, results)) = p.walk(body).last() else {
        return false;
    };
    if p.class(params[at + 1]) != Class::Word {
        return false;
    }
    p.region(c.done)
        .terminator
        .is_some_and(|t| t.exit == Exit::Yield)
        && p.outgoing(c.done) == &params[at..at + 2]
        && p.region(body)
            .terminator
            .is_some_and(|t| t.exit == Exit::Break)
        && p.outgoing(body) == results
}

/// A run may share one capacity check if every intermediate buffer goes
/// straight to the next append. Only scalar calculations may intervene.
/// Limit each reservation to 255 extra elements even on small targets.
impl Reserved {
    fn batches(&mut self, source: &Program, plain: impl Fn(ShapeId) -> bool) {
        let mut facts = None;
        for region in source.regions.ids() {
            let append = |op: &&Op| matches!(op, Op::BufferAppend { .. });
            if source.ops(region).iter().filter(append).nth(1).is_none() {
                continue;
            }
            let (defs, uses) =
                facts.get_or_insert_with(|| (source.definitions(), source.use_counts()));
            let mut run = Vec::new();
            for (op, results) in source.walk(region) {
                let Op::BufferAppend { operands, shape } = *op else {
                    if !scalar_step(op) {
                        run.clear();
                    }
                    continue;
                };
                let args = source.values(operands);
                if let Some(&(previous, start, len, earlier)) = run.last()
                    && (run.len() == usize::from(u8::MAX)
                        || shape != earlier
                        || args[0] != previous
                        || args[1] != start
                        || uses[args[0].index()] != 1
                        || uses[args[1].index()] != 1
                        || !successor(source, defs, args[2], len))
                {
                    run.clear();
                }
                if !plain(shape) || self.written.contains(&results[0]) {
                    run.clear();
                    continue;
                }
                run.push((results[0], results[1], args[2], shape));
                if run.len() >= 2 {
                    let count = u8::try_from(run.len()).expect("bounded run");
                    self.batches.insert(run[0].0, count);
                    self.written.insert(results[0]);
                }
            }
        }
    }
}

const fn scalar_step(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Binary {
                op: Binary::Add,
                ..
            }
    )
}

fn successor(
    source: &Program,
    defs: &super::definitions::Definitions<'_>,
    value: ValueId,
    len: ValueId,
) -> bool {
    let Some(Op::Binary {
        op: Binary::Add,
        left,
        right,
    }) = defs.op(value)
    else {
        return false;
    };
    let step = |x, y| x == len && matches!(defs.op(y), Some(Op::Constant { value: 1 }));
    source.class(value) == Class::Word && (step(left, right) || step(right, left))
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
            prefix: 0,
            minimum: 0,
            shape,
        };
        Some((counted, results[0]))
    });
    let write = writes.next()?;
    let apart = write.0.sequence > count || write.0.sequence + 2 < count;
    (writes.next().is_none() && apart).then_some(write)
}
