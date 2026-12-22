//! Batch unit-stride byte and floating-point maps and sums of narrow integers.
//!
//! Both the scalar expansion and target vector selection read the same steps.
//! For byte maps each word holds even and odd bytes in separate groups of four lanes.
//! Leave the tail and any unsafe overlap to the original scalar loop.

mod clamps;
mod floats;
mod neighbors;
mod rows;
mod sums;
#[cfg(test)]
mod tests;
use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};
use crate::ir::{Direction, Offset, Width};
use barb::float::{Float, Format};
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
            ) || (batch == Batch::Sixteen && matches!(op, Op::Float { .. }))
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
            } else if let Some((first, row)) = rows::read(&p, &defs, body, batch) {
                pass.rows.insert(first, row);
            } else if let Some(sum) = sums::Sum::read(&p, &defs, body) {
                pass.sums.insert(body, sum);
            }
        }
    }
    if pass.rows.is_empty() && pass.maps.is_empty() && pass.sums.is_empty() {
        return p;
    }
    let mut result = rewrite::rebuild(&p, &mut pass);
    result.chunks = pass.chunks;
    result
}

#[derive(Default)]
struct Wide {
    rows: HashMap<ValueId, rows::Row>,
    maps: HashMap<RegionId, Map>,
    sums: HashMap<RegionId, sums::Sum>,
    chunks: Vec<Chunk>,
}

impl Pass for Wide {
    fn op(&mut self, r: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if !self.rows.is_empty()
            && let [first] = results
            && let Some(row) = self.rows.remove(first)
        {
            row.emit(r, b, &mut self.chunks);
        }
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
        let Some(map) = self.maps.remove(&body) else {
            return false;
        };
        let start = r.args(initial)[0];
        let tail = map.emit(r, b, start, &mut self.chunks);
        let values = b.loop_(&[tail], &r.classes(results), |b, args| {
            r.region(b, body, args, self);
        });
        for (&old, new) in results.iter().zip(values) {
            r.stands_for(old, new);
        }
        true
    }
}

#[derive(Clone, Copy)]
// Scalar values are loop invariant. Index and Pair advance by one
// and two elements respectively. Scaled addresses count bytes.
// Byte values carry an inclusive upper bound per lane.
enum Kind {
    Scalar,
    Index,
    Pair,
    Scaled,
    ScaledPair,
    Half(Pairing),
    ScaledHalf(Pairing),
    Parity(ValueId),
    Float,
    Bytes(u64),
    Flipped(ValueId),
    Test(Relation, ValueId, ValueId),
}

#[derive(Clone, Copy)]
enum Lane {
    Plain(Op),
    Positive(ValueId, usize),
    Expand(ValueId, Pairing),
}

struct Map {
    batch: Batch,
    walk: Walk,
    lanes: Vec<(Lane, ValueId)>,
    addresses: Vec<(Op, ValueId)>,
    // First address and additional bytes covered by the overlap check.
    reads: Vec<(ValueId, u64)>,
    bounds: Vec<(ValueId, ValueId)>,
    clamps: Vec<clamps::Limit>,
    row_limit: Option<u64>,
    narrow: Vec<(ValueId, bool)>,
    paired: bool,
    expands: bool,
}

fn high(p: &Program, value: ValueId) -> u64 {
    p.constant_value(value)
        .or_else(|| p.class(value).facts()?.high)
        .unwrap_or(u64::MAX)
}

fn word_limit(c: Class) -> u64 {
    super::model::wrap(c, u64::MAX)
}

// A pre-tested map can advance a byte address instead of an element index.
struct Cursor {
    address: ValueId,
    shift: u16,
}

struct Walk {
    index: ValueId,
    end: ValueId,
    dest: ValueId,
    stored: ValueId,
    offset: Offset,
    format: Option<Format>,
    cursor: Option<Cursor>,
}

impl Walk {
    fn kinds(&self, indices: &[ValueId]) -> HashMap<ValueId, Kind> {
        let mut kind = HashMap::default();
        if let Some(cursor) = &self.cursor {
            kind.insert(cursor.address, Kind::Scaled);
            kind.insert(self.index, Kind::Scaled);
        } else {
            kind.insert(self.index, Kind::Index);
            for &v in indices {
                kind.insert(v, Kind::Index);
            }
        }
        kind
    }

    fn accepts(&self, kinds: &HashMap<ValueId, Kind>) -> bool {
        matches!(
            (self.format, kinds.get(&self.dest), kinds.get(&self.stored)),
            (None, Some(Kind::Index), Some(Kind::Bytes(0..=255)))
                | (Some(_), Some(Kind::Scaled), Some(Kind::Float))
        )
    }

    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index] = *p.values(p.region(body).params) else {
            return None;
        };
        let (end, []) = counted(p, defs, body, index)? else {
            return None;
        };
        let [.., store, _, _] = p.ops(body) else {
            return None;
        };
        Self::store(index, end, *store)
    }

    const fn store(index: ValueId, end: ValueId, op: Op) -> Option<Self> {
        let Op::Store {
            width,
            address: dest,
            value: stored,
            offset,
        } = op
        else {
            return None;
        };
        Some(Self {
            index,
            end,
            dest,
            stored,
            offset,
            cursor: None,
            format: match width {
                Width::Byte => None,
                Width::Word => Some(Format::Binary64),
                Width::Bits32 => Some(Format::Binary32),
                _ => return None,
            },
        })
    }
}

/// The arms of a branch on whether an index is at or below its end, for
/// one before the end and for the end itself.
const fn index_arms(
    relation: Relation,
    then_region: RegionId,
    else_region: RegionId,
) -> Option<[RegionId; 2]> {
    match relation {
        Relation::Equal => Some([else_region, then_region]),
        Relation::Less => Some([then_region, else_region]),
        Relation::FloatNotAbove(_) => None,
    }
}

/// Post-tested unit stride: where the index ends, and the state carried
/// beside it. The scalar loop takes the last step, so it can return anything.
fn counted<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
) -> Option<(ValueId, &'a [ValueId])> {
    let [
        ..,
        Op::Compare {
            relation,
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
    let [again, done] = index_arms(*relation, *then_region, *else_region)?;
    let test = p.region(body).ops.range().end - 2;
    if p.values(p.results[test]) != [*condition]
        || !p.class(*end).fits(W, p.word())
        || p.class(index) == W && p.class(*step) != W
        || !p.class(index).fits(W, p.word())
        || !p.ops(*then_region).is_empty()
        || !p.ops(*else_region).is_empty()
    {
        return None;
    }
    let state = carried(p, done, again, *step)?;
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

fn carried(p: &Program, done: RegionId, again: RegionId, step: ValueId) -> Option<&[ValueId]> {
    let again = p.region(again).terminator?;
    let (next, state) = p.values(again.values).split_first()?;
    (p.region(done).terminator?.exit == Exit::Break
        && again.exit == Exit::Continue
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
        if let Some(walk) = Walk::read(p, defs, body) {
            if walk.format.is_some() && batch != Batch::Sixteen {
                return None;
            }
            return Self::scan(
                p,
                batch,
                walk,
                p.walk(body).take(p.ops(body).len() - 3),
                vec![],
                &[],
            );
        }
        if batch != Batch::Sixteen {
            return None;
        }
        Self::cursor(p, defs, body).or_else(|| Self::pretested(p, defs, body))
    }

    fn scan<'a>(
        p: &Program,
        batch: Batch,
        walk: Walk,
        ops: impl IntoIterator<Item = (&'a Op, &'a [ValueId])>,
        addresses: Vec<(Op, ValueId)>,
        indices: &[ValueId],
    ) -> Option<Self> {
        let mut kind = walk.kinds(indices);
        let mut map = Self {
            batch,
            walk,
            lanes: vec![],
            addresses,
            reads: vec![],
            bounds: vec![],
            clamps: vec![],
            row_limit: None,
            narrow: vec![],
            paired: false,
            expands: false,
        };
        let stencil = !indices.is_empty() && map.walk.format.is_some();
        for (&op, outs) in ops {
            let [out] = *outs else { return None };
            if stencil {
                map.stencil_op(p, &mut kind, op, out)?;
            } else {
                map.record(p, &mut kind, op, out, !indices.is_empty())?;
            }
        }
        let arithmetic = |(op, _): &(Lane, ValueId)| {
            matches!(op, Lane::Plain(Op::Float { .. }) | Lane::Positive(..))
        };
        if kind.contains_key(&map.walk.end)
            || map.reads.is_empty()
            || !map.walk.accepts(&kind)
            || map.walk.format.is_some() && !map.lanes.iter().any(arithmetic)
        {
            return None;
        }
        if stencil {
            map.check_strides(p, &kind)?;
        }
        Some(map)
    }

    fn check_strides(&mut self, p: &Program, kind: &HashMap<ValueId, Kind>) -> Option<()> {
        // A single input counter drives all vector loads. A pair of
        // input pixels advances the output by just one pixel.
        if self.paired && self.expands {
            return None;
        }
        if self.paired
            && self
                .reads
                .iter()
                .any(|(v, _)| !matches!(kind.get(v), Some(Kind::ScaledPair)))
        {
            return None;
        }
        for &(_, out) in &self.addresses {
            if let Some(k @ (Kind::Index | Kind::Pair | Kind::Half(_))) = kind.get(&out)
                && word_limit(p.class(out)) < u64::MAX
            {
                self.narrow.push((out, matches!(k, Kind::Pair)));
            }
        }
        Some(())
    }

    fn inputs(&self, b: &mut Builder, n: ValueId) -> ValueId {
        if self.paired {
            b.shift(W, Direction::Up, n, 1)
        } else {
            n
        }
    }

    fn record(
        &mut self,
        p: &Program,
        kind: &mut HashMap<ValueId, Kind>,
        op: Op,
        out: ValueId,
        guarded: bool,
    ) -> Option<()> {
        let get = |v| kind.get(&v).copied().unwrap_or(Kind::Scalar);
        // Guarded maps splice in the successful read, retaining the
        // comparison as a precondition on the entire run.
        if let Op::Compare {
            relation: Relation::Less,
            left,
            right,
        } = op
        {
            if !guarded || !matches!((get(left), get(right)), (Kind::Index, Kind::Scalar)) {
                return None;
            }
            self.bounds.push((left, right));
            return Some(());
        }
        let k = match self.walk.format {
            None => Kind::of(op, self.walk.offset, get)?,
            Some(f) => floats::classify(p, op, out, f, self.walk.offset, get)?,
        };
        if let Op::Load { address, .. } = op {
            self.reads.push((address, 0));
            if let Kind::ScaledHalf(pairing) = get(address) {
                self.lanes.push((Lane::Expand(address, pairing), out));
                kind.insert(out, k);
                self.expands = true;
                return Some(());
            }
        }
        match k {
            Kind::Bytes(n) if n > 65535 || n > word_limit(p.class(out)) => return None,
            Kind::Bytes(_) | Kind::Float => self.lanes.push((Lane::Plain(op), out)),
            _ => self.addresses.push((op, out)),
        }
        kind.insert(out, k);
        Some(())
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
        let count = b.binary_at(W, Binary::Sub, end, start);
        // Pre-tested cursors may finish at the end. Post-tested loops
        // must execute the original scalar body at least once.
        let last = match &self.walk.cursor {
            Some(cursor) => b.shift(W, Direction::Down, count, cursor.shift),
            None => b.binary(Binary::Sub, count, one),
        };
        let lanes = self.lanes();
        let mask = b.constant(W, !(lanes - 1));
        let len = b.binary(Binary::And, last, mask);
        let mut bad = b.compare(Relation::Less, end, start);
        let empty = b.compare(Relation::Equal, end, start);
        bad = b.binary(Binary::Or, bad, empty);
        // A zip may compare a narrow index to a word length.
        if !b.class(end).fits(class, r.source().word()) {
            let cap = b.constant(W, word_limit(class));
            let wraps = b.compare(Relation::Less, cap, end);
            bad = b.binary(Binary::Or, bad, wraps);
        }
        let (bad, dest, _) = self.guard(r, b, bad, last, one);
        let fail = b.convert(Class::fixed(1), bad);
        let n = b.select(fail, zero, len);
        let skip = b.compare(Relation::Equal, n, zero);
        b.unless(skip, |b| self.batches(r, b, chunks, dest, zero, n));
        let n = match &self.walk.cursor {
            Some(cursor) => b.shift(W, Direction::Up, n, cursor.shift),
            None => b.convert(class, n),
        };
        b.binary_at(class, Binary::Add, start, n)
    }

    fn lanes(&self) -> u64 {
        self.walk
            .format
            .map_or_else(|| self.batch.bytes(), floats::lanes)
    }

    fn batches(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        chunks: &mut Vec<Chunk>,
        dest: ValueId,
        zero: ValueId,
        n: ValueId,
    ) {
        // Row entry and any clamp shortening already reject empty runs.
        let n = self.inputs(b, n);
        let stride = b.constant(W, self.lanes() << u32::from(self.paired));
        b.loop_(&[zero], &[], |b, args| {
            let i = args[0];
            let chunk = self.describe(r, i, dest);
            chunk.emit(b);
            chunks.push(chunk);
            let next = b.binary(Binary::Add, i, stride);
            let done = b.compare(Relation::Equal, next, n);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[next]));
        });
    }

    fn replay(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        mut bad: ValueId,
        last: ValueId,
    ) -> (ValueId, ValueId) {
        let check = |b: &mut Builder, bad, out, last| {
            let max = b.constant(W, word_limit(r.source().class(out)));
            let space = b.binary(Binary::Sub, max, r.value(out));
            let wrap = b.compare(Relation::Less, space, last);
            b.binary(Binary::Or, bad, wrap)
        };
        for &(op, out) in &self.addresses {
            if let Op::Select {
                condition,
                then,
                otherwise,
            } = op
            {
                let class = r.source().class(out);
                let cond = b.convert(Class::fixed(1), r.value(condition));
                let yes = b.convert(class, r.value(then));
                let no = b.convert(class, r.value(otherwise));
                let result = b.select_at(class, cond, yes, no);
                r.stands_for(out, result);
                continue;
            }
            r.plain(b, op, &[out]);
            // Keep checks beside their definitions when the run length
            // is known up front, so their inputs die immediately.
            if self.row_limit.is_none()
                && word_limit(r.source().class(out)) < u64::MAX
                && !matches!(op, Op::Constant { .. })
            {
                bad = check(b, bad, out, last);
            }
        }
        let (mut bad, last) = self.limit_run(r, b, bad, last);
        let inputs = self.inputs(b, last);
        for &(out, paired) in &self.narrow {
            bad = check(b, bad, out, if paired { inputs } else { last });
        }
        (bad, last)
    }

    // The address of each access must advance without a narrow wrap.
    // With equal strides and offsets, only a write ahead of a read
    // by less than a batch can change what that read sees in the batch.
    fn guard(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        bad: ValueId,
        last: ValueId,
        one: ValueId,
    ) -> (ValueId, ValueId, ValueId) {
        let (mut bad, last) = self.replay(r, b, bad, last);
        let inputs = self.inputs(b, last);
        for &(at, end) in &self.bounds {
            // With room for the exclusive endpoint one comparison
            // covers both starting past the end and running short.
            if let Some(n) = self.row_limit
                && n <= (u64::MAX - high(r.source(), at)) >> u32::from(self.paired)
            {
                let stop = b.binary_at(W, Binary::Add, r.value(at), inputs);
                let short = b.compare(Relation::Less, r.value(end), stop);
                bad = b.binary(Binary::Or, bad, short);
                continue;
            }
            let at = r.value(at);
            let end = r.value(end);
            let past = b.compare(Relation::Less, end, at);
            let room = b.binary_at(W, Binary::Sub, end, at);
            let short = b.compare(Relation::Less, room, inputs);
            bad = b.binary(Binary::Or, bad, past);
            bad = b.binary(Binary::Or, bad, short);
        }
        let dest = b.convert(W, r.value(self.walk.dest));
        bad = self.overlap(r, b, bad, dest, inputs, one);
        (bad, dest, last)
    }

    fn overlap(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        mut bad: ValueId,
        dest: ValueId,
        inputs: ValueId,
        one: ValueId,
    ) -> ValueId {
        let span = self
            .walk
            .format
            .map_or_else(|| self.batch.bytes(), |_| floats::BYTES);
        // For decimation exclude distances 1..bytes over the whole input.
        // Expansion can catch up from behind. Its two forbidden intervals
        // form [1 - bytes, bytes - 1], including exact alias. check_span
        // already guarantees twice the output length fits one word.
        let (bias, limit) = if self.paired || self.expands {
            let bytes = b.shift(
                W,
                Direction::Up,
                inputs,
                floats::scale(self.walk.format.unwrap()),
            );
            if self.expands {
                let bias = b.binary(Binary::Sub, bytes, one);
                (Some(bias), b.binary(Binary::Add, bytes, bias))
            } else {
                (None, b.binary(Binary::Sub, bytes, one))
            }
        } else {
            (None, b.constant(W, span - 1))
        };
        for &(v, extra) in &self.reads {
            let limit = if extra == 0 {
                limit
            } else if self.paired || self.expands {
                let more = b.constant(W, extra);
                b.binary(Binary::Add, limit, more)
            } else {
                b.constant(W, span - 1 + extra)
            };
            let from = b.convert(W, r.value(v));
            let distance = b.binary(Binary::Sub, dest, from);
            let shifted = match bias {
                Some(offset) => b.binary(Binary::Add, distance, offset),
                None => b.binary(Binary::Sub, distance, one),
            };
            let conflict = b.compare(Relation::Less, shifted, limit);
            bad = b.binary(Binary::Or, bad, conflict);
        }
        bad
    }
}

impl Chunk {
    /// Stores to skip when replacing the scalar expansion with a vector.
    #[must_use]
    pub fn stores(&self) -> u64 {
        self.format
            .map_or_else(|| self.batch.bytes() / 8, floats::lanes)
    }

    fn emit(&self, b: &mut Builder) {
        if let Some(f) = self.format {
            self.floats(b, f);
            return;
        }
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
                Step::Expand(..) | Step::Positive(_) | Step::Float(..) | Step::Broadcast(_) => {
                    unreachable!()
                }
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

/// Four output pixels from two consecutive input centers. Offsets
/// start at the lowest address used by each load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pairing {
    Centers,
    Neighbors,
}
impl Pairing {
    const fn offset(self, lane: u64) -> u64 {
        match self {
            Self::Centers => lane / 2,
            Self::Neighbors => lane / 2 + 2 * (lane % 2),
        }
    }
}

/// Lane operations in evaluation order. Operands index earlier results.
#[derive(Clone, Copy, Debug)]
pub enum Step {
    Expand(ValueId, Pairing),
    /// Clear nonpositive lanes to +0, preserving all NaN bits.
    Positive(usize),
    Broadcast(ValueId),
    Float(Float, usize, usize),
    Load(ValueId),
    Add(usize, usize),
    Shift(Direction, usize, u16),
}

/// A vector equivalent of the scalar operations through the batch’s last store.
/// The loop counter and the tail remain ordinary Machine IR.
#[derive(Clone, Debug)]
pub struct Chunk {
    /// Load alternate elements. The batch index counts input elements.
    pub paired: bool,
    pub format: Option<Format>,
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
        let (steps, stored) = self.steps(r);
        Chunk {
            paired: self.paired,
            format: self.walk.format,
            batch: self.batch,
            index,
            dest,
            offset: self.walk.offset,
            steps,
            stored,
        }
    }

    fn steps(&self, r: &Rebuild<'_>) -> (Vec<Step>, usize) {
        let mut steps = vec![];
        let mut ids = HashMap::default();
        for &(lane, out) in &self.lanes {
            let op = match lane {
                Lane::Plain(op) => op,
                Lane::Expand(address, pattern) => {
                    ids.insert(out, steps.len());
                    steps.push(Step::Expand(r.value(address), pattern));
                    continue;
                }
                Lane::Positive(v, squares) => {
                    floats::positive_steps(&mut steps, self.walk.format.unwrap(), ids[&v], squares);
                    ids.insert(out, steps.len() - 1);
                    continue;
                }
            };
            let step = match op {
                Op::Load { address, .. } => Step::Load(r.value(address)),
                Op::Float { float, operands } => {
                    let args = r.source().values(operands);
                    let mut input = |v| broadcast(&mut steps, &ids, r, v);
                    Step::Float(float, input(args[0]), input(args[1]))
                }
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
        (steps, ids[&self.walk.stored])
    }
}

fn broadcast(
    steps: &mut Vec<Step>,
    ids: &HashMap<ValueId, usize>,
    r: &Rebuild<'_>,
    v: ValueId,
) -> usize {
    ids.get(&v).copied().unwrap_or_else(|| {
        steps.push(Step::Broadcast(r.value(v)));
        steps.len() - 1
    })
}
