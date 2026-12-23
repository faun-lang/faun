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

use super::sequence::Placed;
use super::{Binary, Class, Exit, Op, Program, Range, RegionId, Relation, ShapeId, ValueId};

/// Which end of its list a loop writes at.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum End {
    Front,
    Back,
}

impl End {
    /// Where a sequence growing at this end lies in a new buffer.
    pub(super) const fn placed(self) -> Placed {
        match self {
            Self::Front => Placed::AtEnd,
            Self::Back => Placed::AtStart,
        }
    }
}

/// The loop writes `count` rows of `width` elements (one if absent).
/// Both refer to loop parameters. The three starting at `sequence`
/// hold the output buffer, start and length.
#[derive(Clone, Copy)]
pub(super) struct Counted {
    pub(super) sequence: usize,
    pub(super) count: usize,
    pub(super) width: Option<usize>,
    pub(super) end: End,
    pub(super) shape: ShapeId,
    pub(super) prefix: u8,
    // Room for a bounded concatenation around the result, including its prefix.
    pub(super) minimum: u8,
}

#[derive(Default)]
pub(super) struct Reserved {
    /// Consecutive appends or pushes, keyed by the first result buffer.
    pub(super) batches: HashMap<ValueId, u8>,
    pub(super) loops: HashMap<RegionId, Counted>,
    /// The buffer each such loop's write answers, which needs no asking.
    pub(super) written: HashSet<ValueId>,
    // Which part of a concatenation can supply its destination.
    pub(super) pieces: HashMap<ValueId, (RegionId, usize)>,
    // A successful transfer consumes the immediately following release.
    pub(super) transferred: std::cell::Cell<Option<ValueId>>,
    covered: HashSet<RegionId>,
    fronts: HashMap<ValueId, RegionId>,
    // Only entries for which lowering actually provided fresh front room.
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
        // A push consumes one slot only if it takes the exact buffer and start
        // returned by a fresh builder. Stay in one region, so no nested loop
        // can spend the same slot more than once.
        let mut room = HashMap::default();
        let mut walk = source.walk(region).peekable();
        while let Some((&op, results)) = walk.next() {
            if let Op::Loop { body, .. } = op
                && let Some(c) = countdown(source, body)
                && let Some((plan, written)) = self.builder(source, body, &c, uses)
                && plain(plan.shape)
            {
                self.loops.insert(body, plan);
                self.written.insert(written);
                if plan.end == End::Back
                    && results.len() == 2
                    && returns_builder(source, body, c.done, plan.sequence, 2)
                {
                    room.insert(results[0], (results[1], body));
                }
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
        c: &Countdown,
        uses: &std::cell::OnceCell<Vec<usize>>,
    ) -> Option<(Counted, ValueId)> {
        if let Some(single) = counted(p, body, c) {
            return Some(single);
        }
        let (plan, written, inner) = nested(p, body, c, uses)?;
        // Visit order is arbitrary. Remove the inner reservation only
        // after every region has been scanned.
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
    for (index, part) in parts.as_chunks::<3>().0.iter().enumerate() {
        if part[0] == buffer {
            return (part[1] == start).then_some((index, prefix));
        }
        prefix = prefix.checked_add(u8::try_from(p.constant_value(part[2])?).ok()?)?;
    }
    None
}

fn returns_builder(p: &Program, body: RegionId, done: RegionId, at: usize, fields: usize) -> bool {
    let params = p.values(p.region(body).params);
    let Some((_, results)) = p.walk(body).last() else {
        return false;
    };
    if p.class(params[at + 1]) != Class::Word {
        return false;
    }
    p.yielded(done) == Some(&params[at..at + fields])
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

/// A run may share one capacity check if every intermediate buffer goes
/// straight to the next write at the same end. Only scalar calculations may
/// intervene.
/// Limit each reservation to 255 extra elements even on small targets.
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
                // The list written holds its only claim, so giving up another
                // leaves it alone.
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

/// The end `op` adds an element at, and its operands.
const fn write_at_end(op: &Op) -> Option<(End, Range, ShapeId)> {
    match *op {
        Op::BufferAppend { operands, shape } => Some((End::Back, operands, shape)),
        Op::BufferPush { operands, shape } => Some((End::Front, operands, shape)),
        _ => None,
    }
}

/// Whether `op` only works out numbers, which it may read from a list.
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

/// A branch may read other inputs but must yield without writing or
/// escaping. Reads of the builder itself are checked separately.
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
                .is_some_and(|values| numbers(source, values))
                && source.walk(region).all(|(op, _)| reckons(source, op))
        }),
        Op::Loop { body, .. } => turns(source, body),
        _ => false,
    }
}

/// Whether a loop of `body`, or a branch in it, reckons as a branch may
/// and answers only numbers.
fn turns(source: &Program, region: RegionId) -> bool {
    let leaves = source.region(region).terminator.is_none_or(|end| {
        end.exit.is_leaving()
            || end.exit == Exit::Break && !numbers(source, source.values(end.values))
    });
    !leaves
        && source.walk(region).all(|(op, _)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => turns(source, then_region) && turns(source, else_region),
            _ => reckons(source, op),
        })
}

fn numbers(source: &Program, values: &[ValueId]) -> bool {
    values.iter().all(|&value| !source.class(value).is_buffer())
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
        flat.ops
            .iter()
            .all(|(op, _)| !nests(op) || reckons(source, op))
            .then_some(flat)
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
}

/// The loop of `body` as a counted one, and the buffer its write answers.
///
/// The body asks last whether the count is zero. Where it is, the loop is
/// left; where it is not, one element is written to the list, which nothing
/// else in the loop reads, and the loop continues with one fewer to come.
fn counted(source: &Program, body: RegionId, c: &Countdown) -> Option<(Counted, ValueId)> {
    let params = source.values(source.region(body).params);
    let Countdown { count, done, step } = *c;
    let leaves = |region: RegionId| source.region(region).terminator.map(|end| end.exit);
    if leaves(done) == Some(Exit::Continue) || leaves(step) != Some(Exit::Continue) {
        return None;
    }
    let next = source.outgoing(step);
    Flat::of(source, done)?;
    let step = Flat::of(source, step)?;
    let (counted, written) = written(source, &step, params, count)?;
    let list = params[counted.sequence];
    // Include reads in branches computing the element, which may read
    // elements the list has. Only the write may otherwise use the old
    // buffer, and its result goes straight to Continue.
    let mut reads = source
        .walk_within(body)
        .filter(|(op, _)| !matches!(op, Op::BufferField { .. }))
        .flat_map(|(op, _)| source.operands(op))
        .filter(|&v| v == list || v == written);
    let read_once = reads.next() == Some(list) && reads.next().is_none();
    let at = counted.sequence;
    let carried = next[at] == written
        && step.wrote(next[at + 1]) == step.wrote(written)
        && step.steps(next[at + 2], Binary::Add, params[at + 2])
        && step.steps(next[count], Binary::Sub, params[count]);
    (read_once && carried).then_some((counted, written))
}

/// A loop asking last whether its parameter `count` is zero.
struct Countdown {
    count: usize,
    done: RegionId,
    step: RegionId,
}

fn countdown(source: &Program, body: RegionId) -> Option<Countdown> {
    let params = source.values(source.region(body).params);
    let mut asked = Flat::collect(source, body);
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
            width: None,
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

/// Each outer step hands its builder to an inner countdown, then carries
/// the entire result forward. The inner trip count must be the same outer
/// parameter on every iteration. Reject data-dependent rows and aliases.
fn nested(
    p: &Program,
    body: RegionId,
    c: &Countdown,
    uses: &std::cell::OnceCell<Vec<usize>>,
) -> Option<(Counted, ValueId, RegionId)> {
    let params = p.values(p.region(body).params);
    let next = p.outgoing(c.step);
    let (inner, args, results) = inner_loop(p, c, params)?;
    let inner_countdown = countdown(p, inner)?;
    let (mut plan, written) = counted(p, inner, &inner_countdown)?;

    let width = params.iter().position(|&x| x == args[plan.count])?;
    let at = params
        .windows(3)
        .position(|s| s == &args[plan.sequence..plan.sequence + 3])?;
    if next[width] != params[width]
        || &next[at..at + 3] != results
        || !returns_builder(p, inner, inner_countdown.done, plan.sequence, 3)
        || p.yielded(c.done) != Some(&params[at..at + 3])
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
    plan.count = c.count;
    plan.width = Some(width);
    plan.sequence = at;
    Some((plan, written, inner))
}

fn inner_loop<'a>(
    p: &'a Program,
    c: &Countdown,
    params: &[ValueId],
) -> Option<(RegionId, &'a [ValueId], &'a [ValueId])> {
    let next = p.outgoing(c.step);
    let mut step = Flat::collect(p, c.step);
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
    if p.region(c.step).terminator?.exit != Exit::Continue
        || !step.steps(next[c.count], Binary::Sub, params[c.count])
        || !step.ops.iter().all(|(op, _)| reckons(p, op))
        || results.len() != 3
    {
        return None;
    }
    Some((inner, p.values(initial), results))
}
