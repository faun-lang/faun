//! Eliminate a temporary sequence consumed by a prepend or append.

use super::{
    Binary, Builder, Class, Exit, HashMap, Op, Program, Range, RegionId, ShapeId, Simplify,
    ValueId, Wrote, rewrite,
};
use crate::ir::{BufferSlice, Terminator};

/// The start returned alongside a buffer, and the push that produced it.
#[derive(Clone, Copy)]
pub(super) struct Pushed {
    start: ValueId,
    appended: bool,
    operands: Range,
    shape: ShapeId,
}

/// Both results must have a single use. An escaping buffer may be read
/// through its address; a separately used start keeps the push live.
pub(super) fn temporary_pushes(source: &Program, uses: &[usize]) -> HashMap<ValueId, Pushed> {
    if !source
        .ops
        .iter()
        .any(|op| matches!(op, Op::BufferPrepend { .. } | Op::BufferExtend { .. }))
    {
        return HashMap::default();
    }
    let mut pushes = HashMap::default();
    for region in source.regions.ids() {
        // Only move an append past the pushes that built its source.
        let mut next = None;
        for (op, results) in source.walk(region).rev() {
            if let (Op::BufferPush { operands, shape }, &[buffer, start]) = (*op, results)
                && uses[buffer.index()] == 1
                && uses[start.index()] == 1
            {
                pushes.insert(
                    buffer,
                    Pushed {
                        start,
                        appended: next == Some(buffer),
                        operands,
                        shape,
                    },
                );
            }
            next = match *op {
                Op::BufferExtend { operands, .. } => Some(source.values(operands)[3]),
                Op::BufferPush { operands, .. } if next == Some(results[0]) => {
                    Some(source.values(operands)[0])
                }
                op if scalar(op) => next,
                _ => None,
            };
        }
    }
    pushes
}

#[derive(Clone, Copy)]
enum Tail {
    Byte(ValueId),
    Slice(BufferSlice),
}

#[derive(Clone, Copy)]
struct Piece {
    result: [ValueId; 2],
    shape: ShapeId,
    first: BufferSlice,
    tail: Tail,
}

impl Piece {
    /// A byte pushed onto an empty buffer or two concatenated byte slices.
    fn of(source: &Program, wrote: &Wrote<'_>, op: Op, results: &[ValueId]) -> Option<Self> {
        let (shape, first, tail) = match op {
            Op::BufferPush { operands, shape } => {
                let args = source.values(operands);
                let first = BufferSlice::read(args);
                if wrote.number(first.len) != Some(0)
                    || !matches!(wrote.op(first.buffer), Some(Op::BufferEmpty { .. }))
                {
                    return None;
                }
                (shape, first, Tail::Byte(args[3]))
            }
            Op::BufferExtend { operands, shape } => {
                let args = source.values(operands);
                (
                    shape,
                    BufferSlice::read(args),
                    Tail::Slice(BufferSlice::read(&args[3..])),
                )
            }
            _ => return None,
        };
        Some(Self {
            result: [results[0], results[1]],
            shape,
            first,
            tail,
        })
    }

    fn uses(self, uses: &[usize], count: usize) -> bool {
        self.result.iter().all(|v| uses[v.index()] == count)
    }

    // A view into the result must keep its original bounds.
    fn whole(self, wrote: &Wrote<'_>, args: &[ValueId]) -> bool {
        if args[..2] != self.result {
            return false;
        }
        let len = args[2];
        let Tail::Slice(last) = self.tail else {
            return wrote.number(len) == Some(1);
        };
        let a = self.first.len;
        let b = last.len;
        matches!(wrote.op(len), Some(Op::Binary { op: Binary::Add, left, right })
            if [left, right] == [a, b] || [left, right] == [b, a])
    }

    /// Keep the first piece intact. For later pieces, extend the running
    /// destination with each slice in order, without building their join.
    fn write(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        onto: Option<BufferSlice>,
    ) -> [ValueId; 2] {
        let remap =
            |part: BufferSlice| BufferSlice::read(&part.operands().map(|v| rebuild.value(v)));
        let first = remap(self.first);
        match (onto, self.tail) {
            (None, Tail::Byte(byte)) => b.buffer_push(first, self.shape, &[rebuild.value(byte)]),
            (Some(dest), Tail::Byte(byte)) => {
                b.buffer_append(dest, self.shape, &[rebuild.value(byte)])
            }
            (None, Tail::Slice(last)) => b.buffer_extend(first, remap(last), self.shape),
            (Some(dest), Tail::Slice(last)) => {
                let [buffer, start] = b.buffer_extend(dest, first, self.shape);
                let len = b.binary_at(Class::Word, Binary::Add, dest.len, first.len);
                b.buffer_extend(
                    BufferSlice::new(buffer, start, len),
                    remap(last),
                    self.shape,
                )
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Pieces {
    joined: HashMap<ValueId, Piece>,
    initial: HashMap<ValueId, Piece>,
}

impl Pieces {
    pub(super) fn of(source: &Program, wrote: &Wrote<'_>, uses: &[usize]) -> Self {
        let mut pieces = Self::default();
        if source.word().bits() >= 32
            && source
                .ops
                .iter()
                .any(|op| matches!(op, Op::BufferExtend { .. }))
        {
            for region in source.regions.ids() {
                pieces.region(source, wrote, uses, region);
            }
        }
        pieces
    }

    fn region(&mut self, source: &Program, wrote: &Wrote<'_>, uses: &[usize], region: RegionId) {
        let mut candidate: Option<Piece> = None;
        for (&op, results) in source.walk(region) {
            match op {
                Op::BufferPush { shape, .. } | Op::BufferExtend { shape, .. }
                    if super::super::fronts::byte_shape(source, shape) =>
                {
                    if let Op::BufferExtend { operands, .. } = op
                        && let Some(piece) = candidate
                        && piece.uses(uses, 1)
                        && matches!(piece.tail, Tail::Byte(_))
                        && piece.shape == shape
                        && piece.whole(wrote, &source.values(operands)[3..])
                    {
                        self.joined.insert(results[0], piece);
                        candidate = None;
                    } else {
                        candidate = Piece::of(source, wrote, op, results);
                    }
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    if let Some(built) = candidate.take()
                        && built.uses(uses, 2)
                    {
                        self.disjoint(source, wrote, [then_region, else_region], built);
                    }
                }
                _ if scalar(op) => {}
                _ => candidate = None,
            }
        }
    }

    /// The first joined element becomes the accumulator. Later elements
    /// can go straight after the separator. Both uses must be in disjoint,
    /// effect-free arms of the same branch.
    fn disjoint(&mut self, source: &Program, wrote: &Wrote<'_>, arms: [RegionId; 2], built: Piece) {
        let reading = |arm| piece_in_arm(source, wrote, arm, built);
        if let [Some(ArmUse::Initial), Some(ArmUse::Appended(result))]
        | [Some(ArmUse::Appended(result)), Some(ArmUse::Initial)] = arms.map(reading)
        {
            self.initial.insert(built.result[0], built);
            self.joined.insert(result, built);
        }
    }

    pub(super) fn start_piece(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        end: Terminator,
    ) -> bool {
        if end.exit != Exit::Continue || self.initial.is_empty() {
            return false;
        }
        let source = rebuild.source();
        let args = source.values(end.values);
        let Some((at, built)) = args
            .iter()
            .enumerate()
            .find_map(|(at, buffer)| self.initial.get(buffer).map(|built| (at, built)))
        else {
            return false;
        };
        let value = |value| rebuild.value(value);
        let [buffer, start] = built.write(rebuild, b, None);
        let mut next = Vec::with_capacity(args.len());
        next.extend(args[..at].iter().copied().map(value));
        next.extend([buffer, start]);
        next.extend(args[at + 2..].iter().copied().map(value));
        b.continue_(&next);
        true
    }
}

const fn scalar(op: Op) -> bool {
    matches!(
        op,
        Op::Constant { .. } | Op::Binary { .. } | Op::Convert { .. } | Op::Compare { .. }
    )
}

enum ArmUse {
    Initial,
    Appended(ValueId),
}

fn piece_in_arm(
    source: &Program,
    wrote: &Wrote<'_>,
    arm: RegionId,
    built: Piece,
) -> Option<ArmUse> {
    let end = source.region(arm).terminator?;
    if end.exit != Exit::Continue {
        return None;
    }
    let mut appended = None;
    for (&op, results) in source.walk(arm) {
        match op {
            Op::BufferExtend {
                operands,
                shape: actual,
            } if actual == built.shape => {
                let args = source.values(operands);
                if built.whole(wrote, &args[3..]) {
                    appended = Some(ArmUse::Appended(results[0]));
                }
            }
            _ if scalar(op) => {}
            _ => return None,
        }
    }
    let initial = source
        .values(end.values)
        .windows(3)
        .any(|args| built.whole(wrote, args));
    if initial {
        Some(ArmUse::Initial)
    } else {
        appended
    }
}

impl Simplify<'_> {
    pub(super) fn append_piece(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        operands: Range,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        let Some(built) = self.pieces.joined.get(&results[0]) else {
            return false;
        };
        let source = rebuild.source();
        let args = source.values(operands);
        debug_assert_eq!(built.shape, shape);
        let [buffer, start, len] = [args[0], args[1], args[2]].map(|value| rebuild.value(value));
        let written = built.write(rebuild, b, Some(BufferSlice::new(buffer, start, len)));
        rebuild.stands_for(results[0], written[0]);
        rebuild.stands_for(results[1], written[1]);
        true
    }

    /// Pushes build the source backwards. Only a prepend reverses it again.
    pub(super) fn join_elements(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let (Op::BufferPrepend { operands, shape } | Op::BufferExtend { operands, shape }) = op
        else {
            unreachable!("a join")
        };
        let append = matches!(op, Op::BufferExtend { .. });
        let args = rebuild.source().values(operands);
        let piece = BufferSlice::read(&args[3..]);
        let Some(elements) = self.short_elements(rebuild, b, piece, shape, append) else {
            return false;
        };
        let [mut buffer, mut first, mut len] =
            [args[0], args[1], args[2]].map(|v| rebuild.value(v));
        for (at, fields) in elements.iter().enumerate() {
            if at > 0 {
                let one = b.constant(Class::Word, 1);
                len = b.binary_at(Class::Word, Binary::Add, len, one);
            }
            let dest = BufferSlice::new(buffer, first, len);
            [buffer, first] = if append {
                b.buffer_append(dest, shape, fields)
            } else {
                b.buffer_push(dest, shape, fields)
            };
        }
        rebuild.stands_for(results[0], buffer);
        rebuild.stands_for(results[1], first);
        true
    }

    fn short_elements(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        piece: BufferSlice,
        shape: ShapeId,
        append: bool,
    ) -> Option<Vec<Vec<ValueId>>> {
        let source = rebuild.source();
        let (mut from, mut first, count) = (piece.buffer, piece.start, piece.len);
        let count = self.number(count)?;
        if !(1..=4).contains(&count) || (append && count == 1) {
            return None;
        }
        // Bound the number of inlined pushes. Verify the exact view at
        // every link before emitting anything, including its tail length.
        let mut elements = Vec::new();
        for tail in (0..count).rev() {
            // A literal suffix may have folded into a static byte before lowering.
            if append
                && tail == 0
                && self.number(first) == Some(0)
                && let Some(Op::Known(id)) = self.wrote.op(from)
                && let known = source.known(id)
                && known.shape == shape
                && known.count == 1
                && super::super::fronts::byte_shape(source, shape)
                && let Some(crate::ir::KnownLeaf::Number(byte)) = known.leaves.iter().next()
            {
                elements.push(vec![b.constant(source.shaped(shape)[0], byte)]);
                break;
            }
            let push = self.pushes.get(&from)?;
            if push.shape != shape || push.start != first || (append && !push.appended) {
                return None;
            }
            let [buffer, start, len, fields @ ..] = source.values(push.operands) else {
                unreachable!("a push takes a sequence and element fields")
            };
            if self.number(*len) != Some(tail) {
                return None;
            }
            elements.push(fields.iter().map(|&v| rebuild.value(v)).collect());
            (from, first) = (*buffer, *start);
        }
        Some(elements)
    }
}

impl Simplify<'_> {
    // Pushing a record onto its own tail is a replacement. Require a
    // read of the old head, so the preceding slot is live and in bounds
    // even when the tail is empty. Replacement preserves shared snapshots.
    pub(super) fn rewrite_head(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        operands: Range,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        let args = rebuild.source().values(operands);
        let tail = BufferSlice::read(args);
        let step = |value, kind| match self.wrote.op(value) {
            Some(Op::Binary { op, left, right })
                if op == kind && self.wrote.number(right) == Some(1) =>
            {
                Some(left)
            }
            _ => None,
        };
        let (Some(start), Some(len)) = (step(tail.start, Binary::Add), step(tail.len, Binary::Sub))
        else {
            return false;
        };
        if !args[3..].iter().any(|&v| {
            matches!(self.wrote.op(v),
            Some(Op::BufferField {buffer, start: pos, shape: read, ..})
                if buffer == tail.buffer && pos == start && read == shape)
        }) {
            return false;
        }
        let sequence = BufferSlice::new(
            rebuild.value(tail.buffer),
            rebuild.value(start),
            rebuild.value(len),
        );
        let zero = b.constant(Class::Word, 0);
        let fields: Vec<_> = args[3..].iter().map(|&v| rebuild.value(v)).collect();
        let written = b.buffer_replace(sequence, zero, shape, &fields);
        for (&old, new) in results.iter().zip(written) {
            rebuild.stands_for(old, new);
        }
        true
    }
}
