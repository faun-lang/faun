//! Removes a temporary sequence that is only built to be prepended or appended
//! to another.

use super::{
    Binary, Builder, Class, Exit, HashMap, Op, Program, Range, RegionId, ShapeId, Simplify,
    ValueId, Wrote, rewrite,
};
use crate::ir::{BufferSlice, Terminator};

/// A push that built a temporary buffer, and the start it returned with that
/// buffer.
#[derive(Clone, Copy)]
pub(super) struct Pushed {
    start: ValueId,
    appended: bool,
    operands: Range,
    shape: ShapeId,
}

/// Finds the pushes whose buffer and start are each used once. With a second
/// use of either, the push has to stay.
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
        // An append can only take the place of pushes that directly led to it,
        // with nothing but scalar code between them.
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
    /// Returns the piece that `op` builds, if it pushes a byte onto an empty
    /// buffer or joins two slices.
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

    // Returns whether `args` is all of the piece. A view of only a part has to
    // keep its own bounds.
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

    /// Writes the piece. Without `onto`, it is built as before. Otherwise its
    /// two parts are appended to `onto` in order, and the piece itself is never
    /// built.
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

    /// Handles text that is joined with a separator.
    ///
    /// The first element becomes the accumulator, and each later one is written
    /// straight after the separator. The two uses of the piece must be in
    /// different arms of one branch, and the arms must have no other effects.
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

    /// Replaces a join with a short sequence by pushing or appending its
    /// elements one at a time. Pushes build a sequence from back to front, so
    /// an append needs them in reverse order.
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
        // A single appended byte stays a copy, because a later pass can join it
        // with the copies next to it.
        let lone_byte = append && count == 1 && super::super::fronts::byte_shape(source, shape);
        if !(1..=4).contains(&count) || lone_byte {
            return None;
        }
        // The limit bounds the code this adds. Nothing is written until every
        // push is known to give exactly this view, with the right length.
        let mut elements = Vec::new();
        for tail in (0..count).rev() {
            // The last byte of a literal may already be a constant in the
            // image.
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
