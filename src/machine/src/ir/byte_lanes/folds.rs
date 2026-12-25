//! Fold floats in order over terms that batches work out.
//!
//! Adding in another order rounds otherwise, so the total takes one term at
//! a time. The terms do not read one another. A run of them is worked out in
//! lanes into a buffer in the frame, and then the total takes each:
//!
//! ```text
//! for i { sum += a[i] / b[i] }
//!   =>  for run { for i in run { t[i] = a[i] / b[i] }; for i in run { sum += t[i] } }
//! ```
//!
//! A float that counts the rounds beside the index is worked out in lanes
//! too, from its first of a run and the numbers from zero up.

use barb::float::{Float, Format, Operation};

use super::{
    Batch, Beside, Binary, Builder, Chunk, Class, Definitions, Direction, Lane, Map, Offset, Op,
    Program, Rebuild, RegionId, Relation, Span, Target, ValueId, W, Walk, any, floats,
};
use crate::ir::Alignment;

/// The terms of a run. Leaving the lanes spills what is in a vector
/// register, and entering them again misses a branch now and then.
const RUN: u64 = 32;

/// The numbers a binary64 counts through one by one.
const WHOLE: u64 = 1 << 53;

pub(super) const fn add(format: Format) -> Float {
    Float {
        format,
        operation: Operation::Add,
    }
}

pub(super) struct Fold {
    map: Map,
    float: Float,
    /// Whether the total is the left operand, whose bits a NaN keeps.
    total_first: bool,
    state: Vec<(ValueId, Carried)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Carried {
    Total,
    /// The same in every round.
    Steady,
    /// A whole number that grows by one each round.
    Ramp,
}

/// What a fold adds to, as the last thing a round does.
struct Total {
    float: Float,
    first: bool,
    param: ValueId,
    update: ValueId,
    term: ValueId,
}

impl Total {
    fn read(p: &Program, defs: &Definitions<'_>, param: ValueId, update: ValueId) -> Option<Self> {
        let Some(Op::Float { float, operands }) = defs.op(update) else {
            return None;
        };
        let &[left, right] = p.values(operands) else {
            return None;
        };
        let first = left == param;
        let term = if first { right } else { left };
        (term != param && (first || right == param)).then_some(Self {
            float,
            first,
            param,
            update,
            term,
        })
    }

    fn walk(&self, index: ValueId, end: ValueId, offset: Offset) -> Walk {
        Walk {
            index,
            ends: vec![end],
            dest: None,
            stored: self.term,
            offset,
            format: Some(self.float.format),
        }
    }
}

/// How a round hands on each parameter beside its index.
struct Round {
    state: Vec<(ValueId, Carried)>,
    /// The one total in the state.
    total: Total,
    /// The values that are only the next round's.
    steps: Vec<ValueId>,
}

fn round(
    p: &Program,
    defs: &Definitions<'_>,
    params: &[ValueId],
    updates: &[ValueId],
    initial: &[ValueId],
) -> Option<Round> {
    let mut state = vec![];
    let mut found = None;
    let mut steps = vec![];
    for ((&param, &update), &first) in params.iter().zip(updates).zip(initial) {
        let carried = if update == param {
            Carried::Steady
        } else if counts(p, defs, param, update, first) {
            steps.push(update);
            Carried::Ramp
        } else {
            if found.is_some() {
                return None;
            }
            found = Some(Total::read(p, defs, param, update)?);
            Carried::Total
        };
        state.push((param, carried));
    }
    let total = found?;
    steps.push(total.update);
    Some(Round {
        state,
        total,
        steps,
    })
}

impl Fold {
    pub(super) fn read(
        p: &Program,
        defs: &Definitions<'_>,
        body: RegionId,
        initial: &[ValueId],
    ) -> Option<Self> {
        let (&index, params) = p.values(p.region(body).params).split_first()?;
        let (end, updates) = super::counted(p, defs, body, index)?;
        let Round {
            state,
            total,
            steps,
        } = round(p, defs, params, updates, &initial[1..])?;
        let ops: Vec<_> = p
            .walk(body)
            .take(p.ops(body).len() - 2)
            .filter(|(_, outs)| !steps.iter().any(|step| outs.contains(step)))
            .collect();
        let reads = |value| {
            ops.iter()
                .any(|(op, _)| p.operands(op).any(|read| read == value))
        };
        if reads(total.param) || steps.iter().any(|&step| step == total.term || reads(step)) {
            return None;
        }
        let ramps: Vec<_> = (state.iter())
            .filter(|&&(param, carried)| carried == Carried::Ramp && reads(param))
            .map(|&(param, _)| param)
            .collect();
        if !ramps.is_empty() && total.float.format != Format::Binary64 {
            return None;
        }
        let walk = total.walk(index, end, loaded_at(&ops));
        let beside = Beside {
            indices: &[],
            ramps: &ramps,
        };
        let map = Map::scan(p, Batch::Sixteen, walk, ops, beside)?;
        let whole = !map.paired && !map.expands && map.clamps.is_empty();
        (whole && divides(&map)).then_some(Self {
            map,
            float: total.float,
            total_first: total.first,
            state,
        })
    }

    /// Runs over all but the last rounds, and the state the scalar loop goes
    /// on from.
    pub(super) fn emit(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        initial: &[ValueId],
        chunks: &mut Vec<Chunk>,
    ) -> Vec<ValueId> {
        let class = r.source().class(self.map.walk.index);
        let start = b.convert(class, initial[0]);
        r.stands_for(self.map.walk.index, start);
        let mut classes = vec![W];
        let mut state = vec![b.constant(W, 0)];
        for (&(param, _), &first) in self.state.iter().zip(&initial[1..]) {
            let class = r.source().class(param);
            let first = b.convert(class, first);
            classes.push(class);
            state.push(first);
            r.stands_for(param, first);
        }
        let Span {
            mut refused,
            last,
            len,
        } = self.map.span(r, b, start, RUN);
        self.map.reach(r, b, &mut refused, last);
        if self.counts() {
            let most = b.constant(W, WHOLE / 2);
            refused.push(b.compare(Relation::Less, most, len));
        }
        let refused = any(b, refused);
        let mut tail = b.if_(
            refused,
            &classes,
            |b| b.yield_(&state),
            |b| {
                let state = self.runs(r, b, &state, &classes, len, chunks);
                b.yield_(&state);
            },
        );
        let done = b.convert(class, tail[0]);
        tail[0] = b.binary_at(class, Binary::Add, start, done);
        tail
    }

    fn counts(&self) -> bool {
        self.state
            .iter()
            .any(|&(_, carried)| carried == Carried::Ramp)
    }

    fn runs(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        state: &[ValueId],
        classes: &[Class],
        len: ValueId,
        chunks: &mut Vec<Chunk>,
    ) -> Vec<ValueId> {
        let format = self.float.format;
        let scale = floats::scale(format);
        let bytes = u32::try_from(RUN << scale).expect("a run is short");
        let terms = b.frame(bytes, Alignment::new(8).expect("a power of two"));
        let numbers = self.counts().then(|| numbers(b));
        b.loop_(state, classes, |b, args| {
            for (&(param, _), &now) in self.state.iter().zip(&args[1..]) {
                r.stands_for(param, now);
            }
            let from = args[0];
            let run = b.constant(W, RUN);
            let to = b.binary(Binary::Add, from, run);
            // A batch reads and writes at the index of the whole loop, past
            // the offset of what it loads.
            let before = b.shift(W, Direction::Up, from, scale);
            let offset = b.constant(W, self.offset(r));
            let before = b.binary(Binary::Add, before, offset);
            let target = Target {
                dest: b.binary(Binary::Sub, terms, before),
                ramp: numbers.map(|numbers| {
                    let at = b.binary(Binary::Sub, numbers, before);
                    b.convert(Class::Address, at)
                }),
            };
            self.map.batches(r, b, chunks, target, from, to);
            let mut next = vec![to];
            next.extend(self.after(b, terms, &args[1..]));
            let done = b.compare(Relation::Equal, to, len);
            b.if_(done, &[], |b| b.break_(&next), |b| b.continue_(&next));
        })
    }

    /// The state after a run of `terms`, from what it was `before` them.
    fn after(&self, b: &mut Builder, terms: ValueId, before: &[ValueId]) -> Vec<ValueId> {
        let state = self.state.iter().zip(before);
        state
            .map(|(&(_, carried), &now)| match carried {
                Carried::Total => self.take(b, terms, now),
                Carried::Steady => now,
                Carried::Ramp => {
                    let run = f64::from(u32::try_from(RUN).expect("a run is short"));
                    let run = b.constant(b.class(now), run.to_bits());
                    b.float(add(Format::Binary64), &[now, run])
                }
            })
            .collect()
    }

    /// `total` with each of a run's `terms`, in order.
    fn take(&self, b: &mut Builder, terms: ValueId, total: ValueId) -> ValueId {
        let format = self.float.format;
        let class = b.class(total);
        let lanes = floats::lanes(format);
        let zero = b.constant(W, 0);
        b.loop_(&[zero, total], &[class], |b, args| {
            let bytes = b.shift(W, Direction::Up, args[0], floats::scale(format));
            let at = b.binary(Binary::Add, terms, bytes);
            let total = (0..lanes).fold(args[1], |total, lane| {
                let offset = i32::try_from(lane << floats::scale(format)).expect("a batch");
                let term = b.load_as(
                    floats::memory(format),
                    at,
                    Offset::Bytes(offset),
                    Class::fixed(format.bits()),
                );
                let operands = if self.total_first {
                    [total, term]
                } else {
                    [term, total]
                };
                let total = b.float(self.float, &operands);
                b.convert(class, total)
            });
            let lanes = b.constant(W, lanes);
            let next = b.binary(Binary::Add, args[0], lanes);
            let run = b.constant(W, RUN);
            let done = b.compare(Relation::Equal, next, run);
            b.if_(
                done,
                &[],
                |b| b.break_(&[total]),
                |b| b.continue_(&[next, total]),
            );
        })[0]
    }

    /// The bytes past an address at which a batch loads and stores.
    fn offset(&self, r: &Rebuild<'_>) -> u64 {
        let bytes = match self.map.walk.offset {
            Offset::Bytes(bytes) => i64::from(bytes),
            Offset::Words(words) => i64::from(words) * i64::from(r.source().word().bits() / 8),
        };
        bytes.cast_unsigned()
    }
}

/// Where a batch loads from past an address: every load is at one offset.
fn loaded_at(ops: &[(&Op, &[ValueId])]) -> Offset {
    let offset = ops.iter().find_map(|(op, _)| match **op {
        Op::Load { offset, .. } => Some(offset),
        _ => None,
    });
    offset.unwrap_or(Offset::Bytes(0))
}

/// Whether the terms take a division. The total takes as long as before, and
/// only a division keeps the terms from being ready when it asks for them.
fn divides(map: &Map) -> bool {
    map.lanes.iter().any(|&(lane, _)| {
        matches!(lane, Lane::Plain(Op::Float { float, .. })
            if float.operation == Operation::Div)
    })
}

/// The address of the numbers from zero up, one for each term of a run.
fn numbers(b: &mut Builder) -> ValueId {
    let numbers = (0_u32..).take(usize::try_from(RUN).expect("a run is short"));
    let numbers: Vec<u8> = numbers
        .flat_map(|number| f64::from(number).to_bits().to_le_bytes())
        .collect();
    let numbers = b.data(&numbers);
    let at = b.address_of(numbers);
    b.convert(W, at)
}

/// Whether `param` is a whole number, from `first`, that grows by one each
/// round.
fn counts(
    p: &Program,
    defs: &Definitions<'_>,
    param: ValueId,
    update: ValueId,
    first: ValueId,
) -> bool {
    let number = |value| p.constant_value(value).map(f64::from_bits);
    let Some(Op::Float { float, operands }) = defs.op(update) else {
        return false;
    };
    float == add(Format::Binary64)
        && matches!(*p.values(operands), [left, right]
            if left == param && number(right) == Some(1.0))
        && number(first).is_some_and(|first| {
            first.is_sign_positive() && first.fract() == 0.0 && first < 4_503_599_627_370_496.0
        })
}
