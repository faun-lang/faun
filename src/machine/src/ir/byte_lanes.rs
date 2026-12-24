//! Batch unit-stride byte and floating-point maps and sums of narrow integers.
//!
//! Both the scalar expansion and target vector selection read the same steps.
//! For byte maps each word holds even and odd bytes in separate groups of four lanes.
//! Leave the tail and any unsafe overlap to the original scalar loop.

mod bytes;
mod clamps;
mod floats;
mod folds;
mod rows;
mod sums;
#[cfg(test)]
mod tests;
use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId};
use crate::ir::{Direction, Offset, Width};
use barb::float::{Float, Format};
use rustc_hash::{FxHashMap as HashMap, FxHashSet};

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
        if let Op::Loop { body, initial } = *op {
            if let Some(map) = Map::read(&p, &defs, body, batch) {
                pass.maps.insert(body, map);
            } else if let Some((first, row)) = rows::read(&p, &defs, body, batch) {
                pass.rows.insert(first, row);
            } else if let Some(sum) = sums::Sum::read(&p, &defs, body) {
                pass.sums.insert(body, sum);
            } else if batch == Batch::Sixteen
                && let Some(fold) = folds::Fold::read(&p, &defs, body, p.values(initial))
            {
                pass.folds.insert(body, fold);
            }
        }
    }
    if pass.is_empty() {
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
    folds: HashMap<RegionId, folds::Fold>,
    chunks: Vec<Chunk>,
}

impl Wide {
    fn is_empty(&self) -> bool {
        self.rows.is_empty()
            && self.maps.is_empty()
            && self.sums.is_empty()
            && self.folds.is_empty()
    }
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
        let args = r.args(initial);
        let tail = if let Some(map) = self.maps.remove(&body) {
            vec![map.emit(r, b, args[0], &mut self.chunks)]
        } else if let Some(fold) = self.folds.remove(&body) {
            fold.emit(r, b, &args, &mut self.chunks)
        } else {
            return false;
        };
        let carried = r.carried(b, body, &tail);
        let values = b.loop_carrying(&carried, &tail, &r.classes(results), |b, args| {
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
    /// The low bits of a value, as many as the bound has.
    Wrapped(ValueId, u64),
    /// One of the last two, as the test of the first two says.
    Chosen(Relation, [ValueId; 4]),
    Positive(ValueId, usize),
    Expand(ValueId, Pairing),
    /// A number that grows by one from each lane to the next.
    Ramp,
}

/// Loop parameters that advance with the index.
#[derive(Clone, Copy, Default)]
struct Beside<'a> {
    /// Each by one.
    indices: &'a [ValueId],
    /// Floats, each by one.
    ramps: &'a [ValueId],
}

impl<'a> Beside<'a> {
    const fn indices(indices: &'a [ValueId]) -> Self {
        Self {
            indices,
            ramps: &[],
        }
    }
}

struct Map {
    batch: Batch,
    walk: Walk,
    lanes: Vec<(Lane, ValueId)>,
    addresses: Vec<(Op, ValueId)>,
    reads: Vec<ValueId>,
    bounds: Vec<(ValueId, ValueId)>,
    clamps: Vec<clamps::Limit>,
    narrow: Vec<(ValueId, bool)>,
    paired: bool,
    expands: bool,
}

fn word_limit(c: Class) -> u64 {
    super::model::wrap(c, u64::MAX)
}

struct Walk {
    index: ValueId,
    end: ValueId,
    /// The address written each round, or none where what is written goes
    /// to a buffer of the batches' own.
    dest: Option<ValueId>,
    stored: ValueId,
    offset: Offset,
    format: Option<Format>,
}

/// Where a run of batches writes, and the addresses beside it that its
/// lanes read.
#[derive(Clone, Copy)]
struct Target {
    dest: ValueId,
    /// The numbers from zero up, where a lane is a [`Lane::Ramp`].
    ramp: Option<ValueId>,
}

/// The rounds of a loop that batches may take.
struct Span {
    /// What says that they may not.
    refused: Vec<ValueId>,
    /// How far the last round is from the first.
    last: ValueId,
    /// The rounds the batches take, which leave at least one.
    len: ValueId,
}

impl Walk {
    fn kinds(&self, indices: &[ValueId]) -> HashMap<ValueId, Kind> {
        let mut kind = HashMap::default();
        kind.insert(self.index, Kind::Index);
        for &v in indices {
            kind.insert(v, Kind::Index);
        }
        kind
    }

    fn accepts(&self, kinds: &HashMap<ValueId, Kind>) -> bool {
        let dest = self.dest.map(|dest| kinds.get(&dest));
        matches!(
            (self.format, dest, kinds.get(&self.stored)),
            (None, Some(Some(Kind::Index)), Some(Kind::Bytes(0..=255)))
                | (Some(_), Some(Some(Kind::Scaled)) | None, Some(Kind::Float))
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
            dest: Some(dest),
            stored,
            offset,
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
    (left == index && p.constant_value(right) == Some(1)).then_some((*end, state))
}

fn carried(p: &Program, done: RegionId, again: RegionId, step: ValueId) -> Option<&[ValueId]> {
    let again = p.region(again).terminator?;
    let (next, state) = p.values(again.values).split_first()?;
    (p.region(done).terminator?.exit == Exit::Break
        && again.exit == Exit::Continue
        && *next == step)
        .then_some(state)
}

impl Map {
    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId, batch: Batch) -> Option<Self> {
        let walk = Walk::read(p, defs, body)?;
        if walk.format.is_some() && batch != Batch::Sixteen {
            return None;
        }
        let ops = p.walk(body).take(p.ops(body).len() - 3);
        Self::scan(p, batch, walk, ops, Beside::default())
    }

    fn scan<'a>(
        p: &Program,
        batch: Batch,
        walk: Walk,
        ops: impl IntoIterator<Item = (&'a Op, &'a [ValueId])>,
        beside: Beside<'_>,
    ) -> Option<Self> {
        let mut kind = walk.kinds(beside.indices);
        let mut map = Self {
            batch,
            walk,
            lanes: vec![],
            addresses: vec![],
            reads: vec![],
            bounds: vec![],
            clamps: vec![],
            narrow: vec![],
            paired: false,
            expands: false,
        };
        for &ramp in beside.ramps {
            kind.insert(ramp, Kind::Float);
            map.lanes.push((Lane::Ramp, ramp));
        }
        for (&op, outs) in ops {
            let [out] = *outs else { return None };
            map.stencil_op(p, &mut kind, op, out)?;
        }
        let arithmetic = |(op, _): &(Lane, ValueId)| {
            matches!(op, Lane::Plain(Op::Float { .. }) | Lane::Positive(..))
        };
        if kind.contains_key(&map.walk.end)
            || map.reads.is_empty() && beside.ramps.is_empty()
            || !map.walk.accepts(&kind)
            || map.walk.format.is_some() && !map.lanes.iter().any(arithmetic)
        {
            return None;
        }
        map.check_strides(p, &kind)?;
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
                .any(|v| !matches!(kind.get(v), Some(Kind::ScaledPair)))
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
    ) -> Option<()> {
        let get = |v| kind.get(&v).copied().unwrap_or(Kind::Scalar);
        let k = match self.walk.format {
            None => bytes::classify(p, op, self.walk.offset, get)?,
            Some(f) => floats::classify(p, op, out, f, self.walk.offset, get)?,
        };
        if let Op::Load { address, .. } = op {
            self.reads.push(address);
            if let Kind::ScaledHalf(pairing) = get(address) {
                self.lanes.push((Lane::Expand(address, pairing), out));
                kind.insert(out, k);
                self.expands = true;
                return Some(());
            }
        }
        let k = match k {
            Kind::Bytes(most) => {
                Kind::Bytes(self.bytes(kind, op, most, word_limit(p.class(out)), out)?)
            }
            Kind::Float => {
                self.lanes.push((Lane::Plain(op), out));
                k
            }
            Kind::Test(..) => k,
            _ => {
                self.addresses.push((op, out));
                k
            }
        };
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
        let one = b.constant(W, 1);
        let zero = b.constant(W, 0);
        let Span {
            mut refused,
            last,
            len,
        } = self.span(r, b, start, self.lanes());
        let (dest, _) = self.guard(r, b, &mut refused, last, one);
        let refused = any(b, refused);
        let n = b.if_(
            refused,
            &[W],
            |b| b.yield_(&[zero]),
            |b| {
                let target = Target { dest, ramp: None };
                self.batches(r, b, chunks, target, zero, len);
                b.yield_(&[len]);
            },
        )[0];
        let n = b.convert(class, n);
        b.binary_at(class, Binary::Add, start, n)
    }

    /// The rounds from `start` that runs of `run` may take.
    fn span(&self, r: &Rebuild<'_>, b: &mut Builder, start: ValueId, run: u64) -> Span {
        let class = b.class(start);
        let end = r.value(self.walk.end);
        let one = b.constant(W, 1);
        let zero = b.constant(W, 0);
        let count = b.binary_at(W, Binary::Sub, end, start);
        // The scalar body must run at least once.
        let last = b.binary(Binary::Sub, count, one);
        let mask = b.constant(W, !(run - 1));
        let len = b.binary(Binary::And, last, mask);
        let mut refused = vec![
            b.compare(Relation::Less, end, start),
            b.compare(Relation::Equal, end, start),
            b.compare(Relation::Equal, len, zero),
        ];
        // A zip may compare a narrow index to a word length.
        if !b.class(end).fits(class, r.source().word()) {
            let cap = b.constant(W, word_limit(class));
            refused.push(b.compare(Relation::Less, cap, end));
        }
        Span { refused, last, len }
    }

    fn lanes(&self) -> u64 {
        self.walk
            .format
            .map_or_else(|| self.batch.bytes(), floats::lanes)
    }

    /// The batches of the rounds from `from` until `n`.
    fn batches(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        chunks: &mut Vec<Chunk>,
        target: Target,
        from: ValueId,
        n: ValueId,
    ) {
        // Row entry and any clamp shortening already reject empty runs.
        let n = self.inputs(b, n);
        let stride = b.constant(W, self.lanes() << u32::from(self.paired));
        b.loop_(&[from], &[], |b, args| {
            let i = args[0];
            let chunk = self.describe(r, i, target);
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
        refused: &mut Vec<ValueId>,
        last: ValueId,
    ) -> ValueId {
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
        }
        let last = self.limit_run(r, b, refused, last);
        let inputs = self.inputs(b, last);
        let mut asked = FxHashSet::default();
        for &(out, paired) in &self.narrow {
            let max = word_limit(r.source().class(out));
            if !asked.insert((r.value(out), max, paired)) {
                continue;
            }
            let max = b.constant(W, max);
            let space = b.binary(Binary::Sub, max, r.value(out));
            refused.push(b.compare(Relation::Less, space, if paired { inputs } else { last }));
        }
        last
    }

    // With equal strides and offsets, only a write ahead of a read
    // by less than a batch can change what that read sees in the batch.
    fn guard(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        refused: &mut Vec<ValueId>,
        last: ValueId,
        one: ValueId,
    ) -> (ValueId, ValueId) {
        let last = self.reach(r, b, refused, last);
        let inputs = self.inputs(b, last);
        let dest = self.walk.dest.expect("a map has where it writes");
        let dest = b.convert(W, r.value(dest));
        self.overlap(r, b, refused, dest, inputs, one);
        (dest, last)
    }

    // The address of each access must advance without a narrow wrap.
    fn reach(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        refused: &mut Vec<ValueId>,
        last: ValueId,
    ) -> ValueId {
        let last = self.replay(r, b, refused, last);
        let inputs = self.inputs(b, last);
        for &(at, end) in &self.bounds {
            let at = r.value(at);
            let end = r.value(end);
            if self.sums_fit(r, b.class(at)) {
                let last = b.binary_at(W, Binary::Add, at, inputs);
                refused.push(b.compare(Relation::Less, end, last));
                continue;
            }
            refused.push(b.compare(Relation::Less, end, at));
            let room = b.binary_at(W, Binary::Sub, end, at);
            refused.push(b.compare(Relation::Less, room, inputs));
        }
        last
    }

    /// Whether a word holds an index of `class` with every element read
    /// added, in a run no narrow index refuses: one longer than an index can
    /// go is refused.
    fn sums_fit(&self, r: &Rebuild<'_>, class: Class) -> bool {
        let limit = |class| u128::from(word_limit(class));
        let longest = self
            .narrow
            .iter()
            .map(|&(index, _)| limit(r.source().class(index)))
            .min();
        longest.is_some_and(|longest| (limit(class) + 2 * longest) >> r.source().word().bits() == 0)
    }

    fn overlap(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        refused: &mut Vec<ValueId>,
        dest: ValueId,
        inputs: ValueId,
        one: ValueId,
    ) {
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
        for &v in &self.reads {
            let from = b.convert(W, r.value(v));
            let distance = b.binary(Binary::Sub, dest, from);
            let shifted = match bias {
                Some(offset) => b.binary(Binary::Add, distance, offset),
                None => b.binary(Binary::Sub, distance, one),
            };
            refused.push(b.compare(Relation::Less, shifted, limit));
        }
    }
}

/// Whether any of `answers` is not zero.
fn any(b: &mut Builder, answers: Vec<ValueId>) -> ValueId {
    answers
        .into_iter()
        .reduce(|any, answer| b.binary(Binary::Or, any, answer))
        .unwrap_or_else(|| b.constant(W, 0))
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
    /// The same number in each lane of bytes.
    Constant(u16),
    /// An operation on two lanes of 16 bits, neither carrying nor borrowing.
    Binary(Binary, usize, usize),
    /// All ones where the first is less than the second, both below 2^15,
    /// and otherwise zero.
    Less(usize, usize),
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
    fn describe(&self, r: &Rebuild<'_>, index: ValueId, target: Target) -> Chunk {
        let (steps, stored) = self.steps(r, target.ramp);
        Chunk {
            paired: self.paired,
            format: self.walk.format,
            batch: self.batch,
            index,
            dest: target.dest,
            offset: self.walk.offset,
            steps,
            stored,
        }
    }

    fn steps(&self, r: &Rebuild<'_>, ramp: Option<ValueId>) -> (Vec<Step>, usize) {
        let mut steps = Steps {
            rebuild: r,
            bytes: self.walk.format.is_none(),
            written: vec![],
            ids: HashMap::default(),
            numbers: HashMap::default(),
        };
        for &(lane, out) in &self.lanes {
            let id = match lane {
                Lane::Plain(op) => steps.plain(op),
                Lane::Expand(address, pattern) => {
                    steps.push(Step::Expand(r.value(address), pattern))
                }
                Lane::Positive(v, squares) => {
                    let input = steps.ids[&v];
                    let format = self.walk.format.unwrap();
                    floats::positive_steps(&mut steps.written, format, input, squares);
                    steps.written.len() - 1
                }
                Lane::Ramp => {
                    let first = steps.push(Step::Broadcast(r.value(out)));
                    let ramp = steps.push(Step::Load(ramp.expect("the numbers of a ramp")));
                    let format = self.walk.format.expect("a ramp of floats");
                    steps.push(Step::Float(folds::add(format), first, ramp))
                }
                Lane::Wrapped(value, limit) => steps.wrapped(value, limit),
                Lane::Chosen(relation, values) => steps.chosen(relation, values),
            };
            steps.ids.insert(out, id);
        }
        let stored = steps.ids[&self.walk.stored];
        (steps.written, stored)
    }
}

/// The steps of a batch being written, and the one that gives each value.
struct Steps<'a> {
    rebuild: &'a Rebuild<'a>,
    bytes: bool,
    written: Vec<Step>,
    ids: HashMap<ValueId, usize>,
    /// The step that fills lanes with each constant.
    numbers: HashMap<u64, usize>,
}

impl Steps<'_> {
    fn push(&mut self, step: Step) -> usize {
        self.written.push(step);
        self.written.len() - 1
    }

    fn plain(&mut self, op: Op) -> usize {
        let step = match op {
            Op::Load { address, .. } => Step::Load(self.rebuild.value(address)),
            Op::Float { float, operands } => {
                let args = self.rebuild.source().values(operands);
                Step::Float(float, self.input(args[0]), self.input(args[1]))
            }
            Op::Binary { op, left, right } => Step::Binary(op, self.input(left), self.input(right)),
            Op::Shift {
                direction,
                value,
                by,
            } => Step::Shift(direction, self.ids[&value], by),
            Op::Convert { value } => return self.ids[&value],
            _ => unreachable!(),
        };
        self.push(step)
    }

    /// The lanes of `v`, each the same where the loop does not change it.
    fn input(&mut self, v: ValueId) -> usize {
        if let Some(&id) = self.ids.get(&v) {
            return id;
        }
        let constant = self.rebuild.source().constant_value(v);
        if let Some(value) = constant.filter(|_| self.bytes) {
            return self.constant(value);
        }
        let value = self.rebuild.value(v);
        let same = |step: &Step| matches!(*step, Step::Broadcast(other) if other == value);
        let shared = constant.and_then(|number| self.numbers.get(&number).copied());
        let written = shared.or_else(|| self.written.iter().position(same));
        let written = written.unwrap_or_else(|| self.push(Step::Broadcast(value)));
        if let Some(number) = constant {
            self.numbers.insert(number, written);
        }
        written
    }
}
