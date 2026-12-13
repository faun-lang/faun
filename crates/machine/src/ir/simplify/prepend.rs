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
    operands: Range,
    shape: ShapeId,
}

fn used_as(
    candidate: Option<(ValueId, Pushed)>,
    uses: &[usize],
    count: usize,
) -> Option<(ValueId, Pushed)> {
    candidate.filter(|&(buffer, push)| {
        uses[buffer.index()] == count && uses[push.start.index()] == count
    })
}

/// Both results must have a single use. An escaping buffer may be read
/// through its address; a separately used start keeps the push live.
pub(super) fn temporary_pushes(source: &Program, uses: &[usize]) -> HashMap<ValueId, Pushed> {
    if !source
        .ops
        .iter()
        .any(|op| matches!(op, Op::BufferPrepend { .. }))
    {
        return HashMap::default();
    }
    let mut pushes = HashMap::default();
    for region in source.regions.ids() {
        for (op, results) in source.walk(region) {
            if let (Op::BufferPush { operands, shape }, &[buffer, start]) = (*op, results)
                && uses[buffer.index()] == 1
                && uses[start.index()] == 1
            {
                pushes.insert(
                    buffer,
                    Pushed {
                        start,
                        operands,
                        shape,
                    },
                );
            }
        }
    }
    pushes
}

#[derive(Default)]
pub(super) struct Singletons {
    joined: HashMap<ValueId, Pushed>,
    initial: HashMap<ValueId, Pushed>,
}

impl Singletons {
    pub(super) fn of(source: &Program, wrote: &Wrote, uses: &[usize]) -> Self {
        let mut singletons = Self::default();
        if source.word().bits() >= 32
            && source
                .ops
                .iter()
                .any(|op| matches!(op, Op::BufferExtend { .. }))
        {
            for region in source.regions.ids() {
                singletons.region(source, wrote, uses, region);
            }
        }
        singletons
    }

    fn region(&mut self, source: &Program, wrote: &Wrote, uses: &[usize], region: RegionId) {
        let mut candidate = None;
        for (&op, results) in source.walk(region) {
            match op {
                Op::BufferPush { operands, shape }
                    if super::super::fronts::byte_shape(source, shape) =>
                {
                    candidate = Some((
                        results[0],
                        Pushed {
                            start: results[1],
                            operands,
                            shape,
                        },
                    ));
                }
                Op::BufferExtend { operands, shape } => {
                    let args = source.values(operands);
                    if let Some((buffer, push)) = used_as(candidate.take(), uses, 1)
                        && push.shape == shape
                        && args[3..5] == [buffer, push.start]
                    {
                        self.joined.insert(results[0], push);
                    }
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    if let Some((buffer, push)) = used_as(candidate.take(), uses, 2)
                        && empty_seed(source, wrote, push)
                    {
                        self.disjoint(source, wrote, [then_region, else_region], buffer, push);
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
    fn disjoint(
        &mut self,
        source: &Program,
        wrote: &Wrote,
        arms: [RegionId; 2],
        buffer: ValueId,
        push: Pushed,
    ) {
        let piece = [buffer, push.start];
        let reading = |arm| piece_in_arm(source, wrote, arm, piece, push.shape);
        if let [Some(ArmUse::Initial), Some(ArmUse::Appended(result))]
        | [Some(ArmUse::Appended(result)), Some(ArmUse::Initial)] = arms.map(reading)
        {
            self.initial.insert(buffer, push);
            self.joined.insert(result, push);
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
        let Some((at, push)) = args
            .iter()
            .enumerate()
            .find_map(|(at, buffer)| self.initial.get(buffer).map(|push| (at, push)))
        else {
            return false;
        };
        let &[seed, start, len, byte] = source.values(push.operands) else {
            unreachable!("a single-byte push");
        };
        let value = |value| rebuild.value(value);
        let [buffer, start] = b.buffer_push(
            BufferSlice::new(value(seed), value(start), value(len)),
            push.shape,
            &[value(byte)],
        );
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

fn empty_seed(source: &Program, wrote: &Wrote, push: Pushed) -> bool {
    let operands = source.values(push.operands);
    wrote.number(operands[2]) == Some(0)
        && matches!(
            wrote.0[operands[0].index()],
            Some((Op::BufferEmpty { .. }, _, _))
        )
}

enum ArmUse {
    Initial,
    Appended(ValueId),
}

fn piece_in_arm(
    source: &Program,
    wrote: &Wrote,
    arm: RegionId,
    piece: [ValueId; 2],
    shape: ShapeId,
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
            } if actual == shape => {
                let args = source.values(operands);
                if args[3..5] == piece && wrote.number(args[5]) == Some(1) {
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
        .any(|args| args[..2] == piece && wrote.number(args[2]) == Some(1));
    if initial {
        Some(ArmUse::Initial)
    } else {
        appended
    }
}

impl Simplify {
    pub(super) fn append_singleton(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        operands: Range,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        let Some(push) = self.singletons.joined.get(&results[0]) else {
            return false;
        };
        let source = rebuild.source();
        let args = source.values(operands);
        let &[seed, _, seed_len, byte] = source.values(push.operands) else {
            return false;
        };
        if self.number(args[5]) != Some(1)
            || self.number(seed_len) != Some(0)
            || !matches!(
                self.wrote.0[seed.index()],
                Some((Op::BufferEmpty { .. }, _, _))
            )
        {
            return false;
        }
        let [buffer, start, len] = [args[0], args[1], args[2]].map(|value| rebuild.value(value));
        let written = b.buffer_append(
            BufferSlice::new(buffer, start, len),
            shape,
            &[rebuild.value(byte)],
        );
        rebuild.stands_for(results[0], written[0]);
        rebuild.stands_for(results[1], written[1]);
        true
    }

    /// A short sequence constructed only to reverse it onto another can
    /// put its elements straight onto that destination, head first.
    pub(super) fn prepend_elements(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        operands: Range,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let &[onto, start, len, mut from, mut first, count] = source.values(operands) else {
            unreachable!("a prepend has two sequence views")
        };
        let Some(count @ 1..=4) = self.number(count) else {
            return false;
        };
        // Bound the number of inlined pushes. Verify the exact view at
        // every link before emitting anything, including its tail length.
        let mut elements = Vec::new();
        for tail in (0..count).rev() {
            let Some(push) = self.pushes.get(&from) else {
                return false;
            };
            if push.shape != shape || push.start != first {
                return false;
            }
            let [buffer, start, len, fields @ ..] = source.values(push.operands) else {
                unreachable!("a push takes a sequence and element fields")
            };
            if self.number(*len) != Some(tail) {
                return false;
            }
            elements.push(fields);
            (from, first) = (*buffer, *start);
        }
        let (mut buffer, mut first, mut len) = (
            rebuild.value(onto),
            rebuild.value(start),
            rebuild.value(len),
        );
        for (at, fields) in elements.iter().enumerate() {
            if at > 0 {
                let one = b.constant(Class::Word, 1);
                len = b.binary_at(Class::Word, Binary::Add, len, one);
            }
            let fields: Vec<_> = fields.iter().map(|&field| rebuild.value(field)).collect();
            [buffer, first] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &fields);
        }
        rebuild.stands_for(results[0], buffer);
        rebuild.stands_for(results[1], first);
        true
    }
}
