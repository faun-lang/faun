//! Reserves room in advance for the elements that a counted loop or a run of
//! writes adds to a list. The entry point is [`reserved`].
//!
//! `List.range` and `List.repeat` compile to a loop that counts down to zero
//! and adds one element in each round. Without this pass, every round tests
//! whether the buffer is shared and whether it has room, and the list is copied
//! to a larger buffer each time it is full. The count says how many elements
//! are coming. So the buffer is made unshared before the loop, with room for
//! all of them, and each round only writes its element.
//!
//! `List.map2` walks several lists at once. Its loop counts each of them down
//! and leaves when the first runs out, so the room to make is the least of the
//! counts.
//!
//! Only elements that hold no claims qualify. If the loop leaves early, the
//! slots that it didn't write then hold nothing to release.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::sequence::Placed;
use super::{Binary, Class, Exit, Op, Program, Range, RegionId, Relation, ShapeId, ValueId};

/// The end of a list that a loop writes at.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum End {
    Front,
    Back,
}

impl End {
    /// Returns where an empty list that grows at this end is placed in a new
    /// buffer.
    pub(super) const fn placed(self) -> Placed {
        match self {
            Self::Front => Placed::AtEnd,
            Self::Back => Placed::AtStart,
        }
    }
}

/// A loop that writes as many rows as the least of `counts`, each with `width`
/// elements, or one if that is absent.
///
/// All the indexes refer to loop parameters. The three starting at `sequence`
/// hold the buffer, start and length of the list.
pub(super) struct Counted {
    pub(super) sequence: usize,
    pub(super) counts: Vec<usize>,
    pub(super) width: Option<usize>,
    pub(super) end: End,
    pub(super) shape: ShapeId,
    pub(super) prefix: u8,
    // The least capacity to allocate. It leaves room for a short concatenation
    // that the list becomes part of, including `prefix`.
    pub(super) minimum: u8,
}

#[derive(Default)]
pub(super) struct Reserved {
    /// The number of writes in each run of appends or pushes, keyed by the
    /// buffer that the first one returns.
    pub(super) batches: HashMap<ValueId, u8>,
    pub(super) loops: HashMap<RegionId, Counted>,
    /// The buffers returned by writes that already have room, so that no test
    /// is needed.
    pub(super) written: HashSet<ValueId>,
    // For the result of a concatenation that can reuse a loop's buffer, that
    // loop and the position of its list among the parts.
    pub(super) pieces: HashMap<ValueId, (RegionId, usize)>,
    // A buffer that a concatenation has just taken over. The release that
    // follows it must be skipped.
    pub(super) transferred: std::cell::Cell<Option<ValueId>>,
    covered: HashSet<RegionId>,
    fronts: HashMap<ValueId, RegionId>,
    // The loops whose buffer was really allocated with room at the front.
    // Lowering doesn't do so for every loop with a `prefix`.
    pub(super) prefixed: std::cell::RefCell<HashSet<RegionId>>,
}

pub(super) fn reserved(source: &Program, plain: impl Fn(ShapeId) -> bool) -> Reserved {
    let mut found = Reserved::default();
    let uses = std::cell::OnceCell::new();
    for region in source.regions.ids() {
        found.builders(source, region, &plain, &uses);
    }
    found.batches(source, plain, &uses);
    found.loops.retain(|id, _| !found.covered.contains(id));
    found
}

impl Reserved {
    fn builders(
        &mut self,
        source: &Program,
        region: RegionId,
        plain: impl Fn(ShapeId) -> bool,
        uses: &std::cell::OnceCell<Vec<usize>>,
    ) {
        // A push can use a reserved slot only if it takes the exact buffer and
        // start that a new builder returned. Only one region is followed, so no
        // nested loop can use a slot twice.
        let mut room = HashMap::default();
        let mut walk = source.walk(region).peekable();
        while let Some((&op, results)) = walk.next() {
            if let Op::Loop { body, .. } = op
                && let Some(c) = countdown(source, body)
                && let Some((plan, written)) = self.builder(source, body, &c, uses)
                && plain(plan.shape)
            {
                if plan.end == End::Back
                    && results.len() == 2
                    && returns_builder(source, body, &c, plan.sequence, 2)
                {
                    room.insert(results[0], (results[1], body));
                }
                self.loops.insert(body, plan);
                self.written.insert(written);
            } else if !room.is_empty() {
                let uses = uses.get_or_init(|| source.use_counts());
                if let Op::BufferPush { operands, shape } = op
                    && let [buffer, from, ..] = source.values(operands)
                    && let Some(&(start, body)) = room.get(buffer)
                    && *from == start
                    && uses[buffer.index()] == 1
                    && self.reserve_front(results[0], body, shape)
                {
                    room.insert(results[0], (results[1], body));
                } else if let Op::BufferConcat { .. } = op
                    && let Some((&Op::Release { value }, _)) = walk.peek().copied()
                    && let Some(&(start, body)) = room.get(&value)
                    && uses[value.index()] == 2
                {
                    self.surround(source, op, results[0], body, [value, start]);
                }
            }
        }
    }

    fn builder(
        &mut self,
        p: &Program,
        body: RegionId,
        c: &Countdown<'_>,
        uses: &std::cell::OnceCell<Vec<usize>>,
    ) -> Option<(Counted, ValueId)> {
        if let Some(single) = counted(p, body, c) {
            return Some(single);
        }
        let (plan, written, inner) = nested(p, body, c, uses)?;
        // Regions are visited in no particular order, so the inner loop's
        // reservation is removed after all of them have been scanned.
        self.covered.insert(inner);
        Some((plan, written))
    }

    fn reserve_front(&mut self, output: ValueId, body: RegionId, shape: ShapeId) -> bool {
        let plan = self.loops.get_mut(&body).expect("a counted loop");
        if plan.shape != shape || plan.prefix == u8::MAX {
            return false;
        }
        plan.prefix += 1;
        self.fronts.insert(output, body);
        true
    }

    pub(super) fn front(&self, result: ValueId) -> bool {
        self.fronts
            .get(&result)
            .is_some_and(|body| self.prefixed.borrow().contains(body))
    }

    // Reserves room for a whole concatenation, if the offset of the loop's list
    // in the result is known. The parts after the list may have variable
    // lengths.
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
    for (index, part) in parts.as_chunks::<3>().0.iter().enumerate() {
        if part[0] == buffer {
            return (part[1] == start).then_some((index, prefix));
        }
        prefix = prefix.checked_add(u8::try_from(p.constant_value(part[2])?).ok()?)?;
    }
    None
}

fn returns_builder(
    p: &Program,
    body: RegionId,
    c: &Countdown<'_>,
    at: usize,
    fields: usize,
) -> bool {
    let params = p.values(p.region(body).params);
    let Some((_, results)) = p.walk(body).last() else {
        return false;
    };
    if p.class(params[at + 1]) != Class::Word {
        return false;
    }
    c.done
        .iter()
        .all(|&done| p.yielded(done) == Some(&params[at..at + fields]))
        && p.region(body)
            .terminator
            .is_some_and(|t| t.exit == Exit::Break)
        && p.outgoing(body) == results
}

struct Run {
    first: ValueId,
    count: u8,
    output: [ValueId; 2],
    len: ValueId,
    end: End,
    shape: ShapeId,
}

/// Finds runs of writes that can share one capacity check.
///
/// Each buffer in a run has to go straight to the next write at the same end.
/// Only releases and scalar calculations may come between them. A run reserves
/// at most 255 extra elements, even on small targets.
impl Reserved {
    fn batches(
        &mut self,
        source: &Program,
        plain: impl Fn(ShapeId) -> bool,
        uses: &std::cell::OnceCell<Vec<usize>>,
    ) {
        let definitions = std::cell::OnceCell::new();
        let single = |v: &ValueId| uses.get_or_init(|| source.use_counts())[v.index()] == 1;
        let defs = || definitions.get_or_init(|| source.definitions());
        for region in source.regions.ids() {
            let mut run: Option<Run> = None;
            for (op, results) in source.walk(region) {
                // The run has the only claim to its list, so releasing another
                // value leaves the list as it is.
                if matches!(op, Op::Release { .. }) || scalar_step(source, op, results) {
                    continue;
                }
                let Some((end, operands, shape)) = write_at_end(op) else {
                    run = None;
                    continue;
                };
                let args = source.values(operands);
                let eligible = plain(shape) && !self.written.contains(&results[0]);
                let (first, count) = if eligible
                    && let Some(prev) = run
                    && (prev.end, prev.shape) == (end, shape)
                    && args[..2] == prev.output
                    && prev.output.iter().all(single)
                    && let Some(count) = prev.count.checked_add(1)
                    && successor(source, defs(), args[2], prev.len)
                {
                    self.batches.insert(prev.first, count);
                    self.written.insert(results[0]);
                    (prev.first, count)
                } else {
                    (results[0], 1)
                };
                run = eligible.then_some(Run {
                    first,
                    count,
                    output: [results[0], results[1]],
                    len: args[2],
                    end,
                    shape,
                });
            }
        }
    }
}

/// Returns the end that `op` adds an element at, its operands and its shape.
const fn write_at_end(op: &Op) -> Option<(End, Range, ShapeId)> {
    match *op {
        Op::BufferAppend { operands, shape } => Some((End::Back, operands, shape)),
        Op::BufferPush { operands, shape } => Some((End::Front, operands, shape)),
        _ => None,
    }
}

/// Returns whether `op` only calculates numbers. It may read them from a list.
fn scalar_step(source: &Program, op: &Op, results: &[ValueId]) -> bool {
    let number = |value: &ValueId| matches!(source.class(*value), Class::Word | Class::Bounded(_));
    let scalar = match *op {
        Op::Constant { .. } | Op::Convert { .. } | Op::BufferField { .. } => true,
        Op::Binary { left, right, .. } | Op::Compare { left, right, .. } => {
            number(&left) && number(&right)
        }
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region].iter().all(|&arm| {
            source
                .walk(arm)
                .all(|(op, results)| scalar_step(source, op, results))
                && source.yielded(arm).is_some()
        }),
        _ => false,
    };
    scalar && results.iter().all(number)
}

fn successor(
    source: &Program,
    defs: &super::definitions::Definitions<'_>,
    value: ValueId,
    len: ValueId,
) -> bool {
    let (left, right) = match (defs.op(len), defs.op(value)) {
        (Some(Op::Constant { value: len }), Some(Op::Constant { value })) => {
            return len.checked_add(1) == Some(value);
        }
        (
            _,
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }),
        ) => (left, right),
        _ => return false,
    };
    let step = |x, y| x == len && matches!(defs.op(y), Some(Op::Constant { value: 1 }));
    source.class(value) == Class::Word && (step(left, right) || step(right, left))
}

const fn nests(op: &Op) -> bool {
    matches!(op, Op::If { .. } | Op::Loop { .. })
}

/// Returns whether `op` only calculates values and writes nothing.
///
/// Both arms of a branch have to yield, and they can't yield a buffer. An arm
/// may read other lists. Reads of the list being built are checked separately.
fn reckons(source: &Program, op: &Op) -> bool {
    match *op {
        Op::BufferField { .. }
        | Op::Float { .. }
        | Op::Truncate { .. }
        | Op::Constant { .. }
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
            source
                .yielded(region)
                .is_some_and(|values| values.iter().all(|&v| !source.class(v).is_buffer()))
                && source.walk(region).all(|(op, _)| reckons(source, op))
        }),
        _ => false,
    }
}

/// The top-level instructions of a region, in order.
struct Flat<'a> {
    ops: Vec<(Op, &'a [ValueId])>,
}

impl<'a> Flat<'a> {
    fn collect(source: &'a Program, region: RegionId) -> Self {
        Self {
            ops: source
                .walk(region)
                .map(|(op, results)| (*op, results))
                .collect(),
        }
    }

    fn of(source: &'a Program, region: RegionId) -> Option<Self> {
        let flat = Self::collect(source, region);
        flat.unbranched(source).then_some(flat)
    }

    fn unbranched(&self, source: &Program) -> bool {
        self.ops
            .iter()
            .all(|(op, _)| !nests(op) || reckons(source, op))
    }

    fn wrote(&self, value: ValueId) -> Option<Op> {
        let wrote = |(_, results): &&(Op, &[ValueId])| results.contains(&value);
        self.ops.iter().find(wrote).map(|&(op, _)| op)
    }

    /// Returns the value that `value` was converted from, following the
    /// conversions in this region.
    fn converted(&self, mut value: ValueId) -> ValueId {
        while let Some(Op::Convert { value: inner }) = self.wrote(value) {
            value = inner;
        }
        value
    }

    fn is_number(&self, value: ValueId, number: u64) -> bool {
        matches!(self.wrote(value), Some(Op::Constant { value }) if value == number)
    }

    /// Returns whether `value` is `of` plus or minus one, as `step` says.
    fn steps(&self, value: ValueId, step: Binary, of: ValueId) -> bool {
        let Some(Op::Binary { op, left, right }) = self.wrote(self.converted(value)) else {
            return false;
        };
        let one_more = |from: ValueId, by: ValueId| from == of && self.is_number(by, 1);
        op == step && (one_more(left, right) || (step == Binary::Add && one_more(right, left)))
    }
}

/// Matches a loop that adds one element in each round, and returns the buffer
/// that its write returns.
///
/// The body tests whether each count is zero, and leaves if one is. Otherwise
/// it writes one element and continues with every count one lower. The element
/// may be calculated from elements already in the list, but nothing else in the
/// loop reads the list.
fn counted(source: &Program, body: RegionId, c: &Countdown<'_>) -> Option<(Counted, ValueId)> {
    let params = source.values(source.region(body).params);
    let leaves = |region: RegionId| source.region(region).terminator.map(|end| end.exit);
    if c.done
        .iter()
        .any(|&done| leaves(done) == Some(Exit::Continue) || Flat::of(source, done).is_none())
        || leaves(c.step) != Some(Exit::Continue)
        || !c.ops.unbranched(source)
    {
        return None;
    }
    let next = source.outgoing(c.step);
    let (counted, written) = written(source, c, params)?;
    let list = params[counted.sequence];
    // Count the reads in branches that calculate the element too. After the
    // write, nothing may use the old buffer, and the new one may only be passed
    // to the next round.
    let of_list = |op: &Op| source.operands(op).any(|v| v == list || v == written);
    let mut uses = source.walk_within(body).filter(|(op, _)| of_list(op));
    let only_elements_read = uses
        .find(|(op, _)| !matches!(op, Op::BufferField { .. }))
        .is_some_and(|(_, results)| results.first() == Some(&written))
        && uses.next().is_none();
    let at = counted.sequence;
    let carried = next[at] == written
        && c.ops.wrote(next[at + 1]) == c.ops.wrote(written)
        && c.ops.steps(next[at + 2], Binary::Add, params[at + 2])
        && c.counts
            .iter()
            .all(|&count| c.ops.steps(next[count], Binary::Sub, params[count]));
    (only_elements_read && carried).then_some((counted, written))
}

/// A loop that tests in turn whether each of its parameters `counts` is zero,
/// and leaves if one is.
struct Countdown<'a> {
    counts: Vec<usize>,
    /// The region for each count that runs if it is zero.
    done: Vec<RegionId>,
    /// The region that runs if no count is zero.
    step: RegionId,
    /// The instructions between the tests, followed by those of `step`.
    ops: Flat<'a>,
}

fn countdown(source: &Program, body: RegionId) -> Option<Countdown<'_>> {
    let mut asked = Flat::collect(source, body);
    let (count, done, step) = question(source, body, &mut asked)?;
    let mut found = Countdown {
        counts: vec![count],
        done: vec![done],
        step,
        ops: Flat::collect(source, step),
    };
    // Follow a nested test only if the region around it yields that test's own
    // results.
    while let Some(&(_, results)) = found.ops.ops.last()
        && source.yielded(found.step) == Some(results)
    {
        let mut before = Flat::collect(source, found.step);
        let Some((count, done, step)) = question(source, body, &mut before) else {
            break;
        };
        found.ops.ops.pop();
        found.ops.ops.extend(Flat::collect(source, step).ops);
        found.counts.push(count);
        found.done.push(done);
        found.step = step;
    }
    Some(found)
}

/// Matches a last instruction that branches on whether a parameter of `body` is
/// zero, and removes it from `asked`.
///
/// Returns the parameter's index, the region for zero and the region for the
/// other case.
fn question(
    source: &Program,
    body: RegionId,
    asked: &mut Flat<'_>,
) -> Option<(usize, RegionId, RegionId)> {
    let params = source.values(source.region(body).params);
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
    (source.class(params[count]) != Class::Natural).then_some((count, then_region, else_region))
}

/// Returns the only write in `c`, if three consecutive loop parameters hold its
/// list and none of them is a count.
fn written(source: &Program, c: &Countdown<'_>, params: &[ValueId]) -> Option<(Counted, ValueId)> {
    let mut writes = c.ops.ops.iter().filter_map(|&(op, results)| {
        let (operands, shape, end) = match op {
            Op::BufferPush { operands, shape } => (operands, shape, End::Front),
            Op::BufferAppend { operands, shape } => (operands, shape, End::Back),
            _ => return None,
        };
        let list = &source.values(operands)[..3];
        let sequence = params.windows(3).position(|held| held == list)?;
        let counted = Counted {
            sequence,
            counts: c.counts.clone(),
            end,
            width: None,
            prefix: 0,
            minimum: 0,
            shape,
        };
        Some((counted, results[0]))
    });
    let write = writes.next()?;
    let held = write.0.sequence..write.0.sequence + 3;
    let apart = c.counts.iter().all(|count| !held.contains(count));
    (writes.next().is_none() && apart).then_some(write)
}

/// Matches a loop that passes its list to an inner counted loop in each round,
/// and carries the whole result to the next round.
///
/// The inner count must be the same outer parameter in every round, so rows
/// whose length depends on data are rejected. The use counts rule out any other
/// reader of the list.
fn nested(
    p: &Program,
    body: RegionId,
    c: &Countdown<'_>,
    uses: &std::cell::OnceCell<Vec<usize>>,
) -> Option<(Counted, ValueId, RegionId)> {
    let params = p.values(p.region(body).params);
    let next = p.outgoing(c.step);
    let ([count], [done]) = (&c.counts[..], &c.done[..]) else {
        return None;
    };
    let (inner, args, results) = inner_loop(p, c.step, *count, params)?;
    let inner_countdown = countdown(p, inner)?;
    let (mut plan, written) = counted(p, inner, &inner_countdown)?;

    let [cols] = plan.counts[..] else {
        return None;
    };
    let width = params.iter().position(|&x| x == args[cols])?;
    let at = params
        .windows(3)
        .position(|s| s == &args[plan.sequence..plan.sequence + 3])?;
    if next[width] != params[width]
        || &next[at..at + 3] != results
        || !returns_builder(p, inner, &inner_countdown, plan.sequence, 3)
        || p.yielded(*done) != Some(&params[at..at + 3])
        || !matches!(p.region(body).terminator?.exit, Exit::Return | Exit::Break)
    {
        return None;
    }
    let list = p.values(p.region(inner).params)[plan.sequence];
    let uses = uses.get_or_init(|| p.use_counts());
    if uses[params[at].index()] != 2
        || uses[list.index()] != 2
        || uses[written.index()] != 1
        || uses[results[0].index()] != 1
    {
        return None;
    }
    plan.counts = vec![*count];
    plan.width = Some(width);
    plan.sequence = at;
    Some((plan, written, inner))
}

fn inner_loop<'a>(
    p: &'a Program,
    outer: RegionId,
    count: usize,
    params: &[ValueId],
) -> Option<(RegionId, &'a [ValueId], &'a [ValueId])> {
    let next = p.outgoing(outer);
    let mut step = Flat::collect(p, outer);
    let (
        Op::Loop {
            initial,
            body: inner,
        },
        results,
    ) = step.ops.pop()?
    else {
        return None;
    };
    if p.region(outer).terminator?.exit != Exit::Continue
        || !step.steps(next[count], Binary::Sub, params[count])
        || !step.ops.iter().all(|(op, _)| reckons(p, op))
        || results.len() != 3
    {
        return None;
    }
    Some((inner, p.values(initial), results))
}
