//! Batch unit-stride byte maps and sums of narrow integers in 8- or 16-bit lanes.
//!
//! Both the word expansion and target vector selection read the same steps.
//! Each word holds even and odd bytes in separate groups of four lanes.
//! Leave the tail and any unsafe overlap to the original scalar loop.

mod sums;
#[cfg(test)]
mod tests;
use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};
use crate::ir::{Direction, Offset, Width};
use rustc_hash::FxHashMap as HashMap;

const W: Class = Class::Word;
const EVEN: u64 = 0x00ff_00ff_00ff_00ff;

/// Number of adjacent bytes whose reads can precede their writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Batch {
    Eight,
    Sixteen,
}

impl Batch {
    #[must_use]
    pub const fn bytes(self) -> u64 {
        match self {
            Self::Eight => 8,
            Self::Sixteen => 16,
        }
    }
}

pub(crate) fn widen(p: Program, batch: Batch) -> Program {
    if p.word().bits() != 64
        || !p.ops.iter().any(|op| {
            matches!(
                op,
                Op::Store {
                    width: Width::Byte,
                    ..
                } | Op::Load {
                    width: Width::Bits16 | Width::Byte,
                    ..
                }
            )
        })
    {
        return p;
    }
    let defs = p.definitions();
    let mut pass = Wide::default();
    for op in &p.ops {
        if let Op::Loop { body, .. } = *op {
            if let Some(map) = Map::read(&p, &defs, body, batch) {
                pass.maps.insert(body, map);
            } else if let Some(sum) = sums::Sum::read(&p, &defs, body) {
                pass.sums.insert(body, sum);
            }
        }
    }
    if pass.maps.is_empty() && pass.sums.is_empty() {
        return p;
    }
    let mut result = rewrite::rebuild(&p, &mut pass);
    result.chunks = pass.chunks;
    result
}

#[derive(Default)]
struct Wide {
    maps: HashMap<RegionId, Map>,
    sums: HashMap<RegionId, sums::Sum>,
    chunks: Vec<Chunk>,
}

impl Pass for Wide {
    fn op(&mut self, r: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { body, initial } = op else {
            return false;
        };
        if let [out] = results
            && let Some(sum) = self.sums.remove(&body)
        {
            let args = r.args(initial);
            let tail = sum.emit(r, b, args[0], args[1]);
            let class = r.source().class(*out);
            let value = b.loop_(&tail, &[class], |b, args| r.region(b, body, args, self));
            r.stands_for(*out, value[0]);
            return true;
        }
        if !results.is_empty() {
            return false;
        }
        let Some(map) = self.maps.remove(&body) else {
            return false;
        };
        let start = r.args(initial)[0];
        let tail = map.emit(r, b, start, &mut self.chunks);
        b.loop_(&[tail], &[], |b, args| r.region(b, body, args, self));
        true
    }
}

#[derive(Clone, Copy)]
// Scalar values are loop invariant. An index advances by exactly one
// until it wraps. Byte values carry an inclusive upper bound per lane.
enum Kind {
    Scalar,
    Index,
    Bytes(u64),
}

struct Map {
    batch: Batch,
    walk: Walk,
    lanes: Vec<(Op, ValueId)>,
    addresses: Vec<(Op, ValueId)>,
    reads: Vec<ValueId>,
}

fn word_limit(c: Class) -> u64 {
    match c.width() {
        Some(bits) if bits < 64 => (1u64 << bits) - 1,
        _ => u64::MAX,
    }
}

struct Walk {
    index: ValueId,
    end: ValueId,
    dest: ValueId,
    stored: ValueId,
    offset: Offset,
}

impl Walk {
    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index] = *p.values(p.region(body).params) else {
            return None;
        };
        let (end, []) = counted(p, defs, body, index)? else {
            return None;
        };
        let [
            ..,
            Op::Store {
                width: Width::Byte,
                address,
                value,
                offset,
            },
            _,
            _,
        ] = p.ops(body)
        else {
            return None;
        };
        Some(Self {
            index,
            end,
            dest: *address,
            stored: *value,
            offset: *offset,
        })
    }
}

/// Post-tested unit stride. On the last step the loop returns exactly
/// the state it would otherwise carry, apart from the index.
fn counted<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
) -> Option<(ValueId, &'a [ValueId])> {
    let [
        ..,
        Op::Compare {
            relation: Relation::Equal,
            left: step,
            right: end,
        },
        Op::If {
            condition,
            then_region,
            else_region,
        },
    ] = p.ops(body)
    else {
        return None;
    };
    let test = p.region(body).ops.range().end - 2;
    if p.values(p.results[test]) != [*condition]
        || !p.class(*end).fits(p.class(index), p.word())
        || p.class(index) == W && p.class(*step) != W
        || !p.class(index).fits(W, p.word())
        || !p.ops(*then_region).is_empty()
        || !p.ops(*else_region).is_empty()
    {
        return None;
    }
    let state = carried(p, *then_region, *else_region, *step)?;
    let Op::Binary {
        op: Binary::Add,
        left,
        right,
    } = defs.op(*step)?
    else {
        return None;
    };
    (left == index && matches!(defs.op(right), Some(Op::Constant { value: 1 })))
        .then_some((*end, state))
}

fn carried(
    p: &Program,
    then_region: RegionId,
    else_region: RegionId,
    step: ValueId,
) -> Option<&[ValueId]> {
    let done = p.region(then_region).terminator?;
    let again = p.region(else_region).terminator?;
    let (next, state) = p.values(again.values).split_first()?;
    (done.exit == Exit::Break
        && again.exit == Exit::Continue
        && state == p.values(done.values)
        && *next == step)
        .then_some(state)
}

impl Kind {
    fn of(op: Op, offset: Offset, get: impl Fn(ValueId) -> Self) -> Option<Self> {
        match op {
            Op::Constant { .. } => Some(Self::Scalar),
            Op::Convert { value } => Some(get(value)),
            Op::Binary { op, left, right } => match (op, get(left), get(right)) {
                (Binary::Add | Binary::Sub, Self::Index, Self::Scalar)
                | (Binary::Add, Self::Scalar, Self::Index) => Some(Self::Index),
                (Binary::Add, Self::Bytes(a), Self::Bytes(b)) => Some(Self::Bytes(a + b)),
                _ => None,
            },
            Op::Load {
                width: Width::Byte,
                address,
                offset: o,
            } if o == offset && matches!(get(address), Self::Index) => Some(Self::Bytes(255)),
            Op::Shift {
                direction,
                value,
                by,
            } if by < 16 => {
                let Self::Bytes(max) = get(value) else {
                    return None;
                };
                Some(Self::Bytes(match direction {
                    Direction::Up => max << by,
                    Direction::Down => max >> by,
                }))
            }
            _ => None,
        }
    }
}

impl Map {
    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId, batch: Batch) -> Option<Self> {
        let walk = Walk::read(p, defs, body)?;
        let mut kind = HashMap::from_iter([(walk.index, Kind::Index)]);
        let mut reads = vec![];
        let mut addresses = vec![];
        let mut lanes = vec![];
        for (&op, outs) in p.walk(body).take(p.ops(body).len() - 3) {
            let [out] = *outs else { return None };
            let k = Kind::of(op, walk.offset, |v| {
                kind.get(&v).copied().unwrap_or(Kind::Scalar)
            })?;
            if let Op::Load { address, .. } = op {
                reads.push(address);
            }
            match k {
                Kind::Bytes(n) if n <= 65535 && n <= word_limit(p.class(out)) => {
                    lanes.push((op, out));
                }
                Kind::Bytes(_) => return None,
                _ => addresses.push((op, out)),
            }
            kind.insert(out, k);
        }
        if kind.contains_key(&walk.end)
            || reads.is_empty()
            || !matches!(kind.get(&walk.dest), Some(Kind::Index))
            || !matches!(kind.get(&walk.stored), Some(Kind::Bytes(0..=255)))
        {
            return None;
        }
        Some(Self {
            batch,
            walk,
            lanes,
            addresses,
            reads,
        })
    }

    fn emit(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        start: ValueId,
        chunks: &mut Vec<Chunk>,
    ) -> ValueId {
        let class = r.source().class(self.walk.index);
        let start = b.convert(class, start);
        r.stands_for(self.walk.index, start);
        let end = r.value(self.walk.end);
        let one = b.constant(W, 1);
        let zero = b.constant(W, 0);
        let bytes = b.binary_at(W, Binary::Sub, end, start);
        // The original loop tests after the body. Leave a nonempty tail.
        let last = b.binary(Binary::Sub, bytes, one);
        let mask = b.constant(W, !(self.batch.bytes() - 1));
        let len = b.binary(Binary::And, last, mask);
        let mut bad = b.compare(Relation::Less, end, start);
        let empty = b.compare(Relation::Equal, end, start);
        bad = b.binary(Binary::Or, bad, empty);
        let (bad, dest) = self.guard(r, b, bad, last, one);
        let fail = b.convert(Class::fixed(1), bad);
        let n = b.select(fail, zero, len);
        let skip = b.compare(Relation::Equal, n, zero);
        b.unless(skip, |b| {
            let stride = b.constant(W, self.batch.bytes());
            b.loop_(&[zero], &[], |b, args| {
                let i = args[0];
                let chunk = self.describe(r, i, dest);
                chunk.emit(b);
                chunks.push(chunk);
                let next = b.binary(Binary::Add, i, stride);
                let done = b.compare(Relation::Equal, next, n);
                b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
            });
        });
        let n = b.convert(class, n);
        b.binary_at(class, Binary::Add, start, n)
    }

    // The address of each access must advance without a narrow wrap.
    // With equal strides and offsets, only a write ahead of a read
    // by less than a batch can change what that read sees in the batch.
    fn guard(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        mut bad: ValueId,
        last: ValueId,
        one: ValueId,
    ) -> (ValueId, ValueId) {
        for &(op, out) in &self.addresses {
            r.plain(b, op, &[out]);
            let cap = word_limit(r.source().class(out));
            if cap < u64::MAX && !matches!(op, Op::Constant { .. }) {
                let max = b.constant(W, cap);
                let space = b.binary(Binary::Sub, max, r.value(out));
                let wrap = b.compare(Relation::Less, space, last);
                bad = b.binary(Binary::Or, bad, wrap);
            }
        }
        let dest = b.convert(W, r.value(self.walk.dest));
        let limit = b.constant(W, self.batch.bytes() - 1);
        for &v in &self.reads {
            let from = b.convert(W, r.value(v));
            let distance = b.binary(Binary::Sub, dest, from);
            let minus = b.binary(Binary::Sub, distance, one);
            let conflict = b.compare(Relation::Less, minus, limit);
            bad = b.binary(Binary::Or, bad, conflict);
        }
        (bad, dest)
    }
}

impl Chunk {
    fn emit(&self, b: &mut Builder) {
        self.word(b, self.index);
        if self.batch == Batch::Sixteen {
            let eight = b.constant(W, 8);
            let high = b.binary(Binary::Add, self.index, eight);
            self.word(b, high);
        }
    }

    fn word(&self, b: &mut Builder, i: ValueId) {
        let mut data: Vec<[ValueId; 2]> = Vec::with_capacity(self.steps.len());
        let mask = b.constant(W, EVEN);
        for &op in &self.steps {
            let pair = match op {
                Step::Load(address) => {
                    let base = b.convert(W, address);
                    let ptr = b.binary(Binary::Add, base, i);
                    let ptr = b.convert(Class::Address, ptr);
                    let word = b.load(Width::Word, ptr, self.offset);
                    let hi = b.shift(W, Direction::Down, word, 8);
                    [word, hi].map(|v| b.binary(Binary::And, v, mask))
                }
                Step::Add(left, right) => {
                    [0, 1].map(|j| b.binary(Binary::Add, data[left][j], data[right][j]))
                }
                Step::Shift(direction, value, by) => data[value].map(|v| {
                    let shifted = b.shift(W, direction, v, by);
                    if direction == Direction::Up {
                        return shifted;
                    }
                    let m = b.constant(W, 0x0001_0001_0001_0001 * (0xffff >> by));
                    b.binary(Binary::And, shifted, m)
                }),
            };
            data.push(pair);
        }
        let [lo, hi] = data[self.stored];
        let hi = b.shift(W, Direction::Up, hi, 8);
        let combined = b.binary(Binary::Or, lo, hi);
        let dest = b.binary(Binary::Add, self.dest, i);
        let dest = b.convert(Class::Address, dest);
        b.store(Width::Word, dest, self.offset, combined);
    }
}

/// Lane operations in evaluation order. Operands index earlier results.
#[derive(Clone, Copy, Debug)]
pub enum Step {
    Load(ValueId),
    Add(usize, usize),
    Shift(Direction, usize, u16),
}

/// A vector equivalent of the word operations through the batch’s last store.
/// The loop counter and the tail remain ordinary Machine IR.
#[derive(Clone, Debug)]
pub struct Chunk {
    pub batch: Batch,
    pub index: ValueId,
    pub dest: ValueId,
    pub offset: Offset,
    pub steps: Vec<Step>,
    pub stored: usize,
}

impl Program {
    #[must_use]
    pub fn byte_chunks(&self) -> &[Chunk] {
        &self.chunks
    }
}

impl Map {
    fn describe(&self, r: &Rebuild<'_>, index: ValueId, dest: ValueId) -> Chunk {
        let mut steps = vec![];
        let mut ids = HashMap::default();
        for &(op, out) in &self.lanes {
            let step = match op {
                Op::Load { address, .. } => Step::Load(r.value(address)),
                Op::Binary { left, right, .. } => Step::Add(ids[&left], ids[&right]),
                Op::Shift {
                    direction,
                    value,
                    by,
                } => Step::Shift(direction, ids[&value], by),
                Op::Convert { value } => {
                    ids.insert(out, ids[&value]);
                    continue;
                }
                _ => unreachable!(),
            };
            ids.insert(out, steps.len());
            steps.push(step);
        }
        Chunk {
            batch: self.batch,
            index,
            dest,
            offset: self.walk.offset,
            steps,
            stored: ids[&self.walk.stored],
        }
    }
}
