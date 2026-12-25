//! Batch unit-stride byte and floating-point maps, sums of narrow integers
//! and totals of bytes.
//!
//! Both the scalar expansion and target vector selection read the same steps.
//! For byte maps each word holds even and odd bytes in separate groups of four lanes.
//! Leave the tail and any unsafe overlap to the original scalar loop.

mod bytes;
mod clamps;
mod floats;
mod folds;
mod parities;
mod remainders;
mod rounds;
mod rows;
mod sums;
#[cfg(test)]
mod tests;
mod totals;
use rounds::{Rounds, counted, index_arms};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, FunctionId, Op, Program, RegionId, Relation, ValueId};
use crate::ir::block::Native;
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

/// Whether any loop of `p` could read or write what a batch holds.
fn may_batch(p: &Program, batch: Batch) -> bool {
    p.word().bits() == 64
        && p.ops.iter().any(|op| {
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
}

/// Batches the loops of `p`. `blocks` says which operations on a whole run the
/// target selects.
pub(crate) fn widen(p: Program, batch: Batch, blocks: Native) -> Program {
    if !may_batch(&p, batch) {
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
            } else if batch == Batch::Sixteen
                && let Some(totals) = totals::Totals::read(&p, &defs, body)
            {
                pass.totals.insert(body, totals);
            } else if blocks.remainders
                && let Some(remainder) = remainders::Remainder::read(&p, &defs, body)
            {
                pass.remainders.insert(body, remainder);
            }
        }
    }
    if pass.is_empty() {
        return p;
    }
    let mut p = p;
    if !pass.remainders.is_empty() {
        pass.carryless = Some(remainders::ask_for_carryless(&mut p));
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
    totals: HashMap<RegionId, totals::Totals>,
    remainders: HashMap<RegionId, remainders::Remainder>,
    /// The routine that says whether remainders can be taken, if there are any.
    carryless: Option<FunctionId>,
    chunks: Vec<Chunk>,
}

impl Wide {
    fn is_empty(&self) -> bool {
        self.rows.is_empty()
            && self.maps.is_empty()
            && self.sums.is_empty()
            && self.folds.is_empty()
            && self.totals.is_empty()
            && self.remainders.is_empty()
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
        } else if let Some(totals) = self.totals.remove(&body) {
            totals.emit(r, b, &args, &mut self.chunks)
        } else if let Some(remainder) = self.remainders.remove(&body) {
            let available = self.carryless.expect("a routine to ask");
            remainder.emit(r, b, &args, available)
        } else {
            return false;
        };
        let values = b.loop_at(&r.held(body), &tail, &r.classes(results), |b, args| {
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
    Bytes(Held),
    /// A byte less a number, modulo 2^64: above every number a byte can be
    /// where the byte is less.
    Past(ValueId, u64),
    Flipped(ValueId),
    Test(Relation, ValueId, ValueId),
}

/// The least and the most a lane holds.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Held {
    least: u64,
    most: u64,
}

impl Held {
    const BYTE: Self = Self {
        least: 0,
        most: 255,
    };

    const fn up_to(most: u64) -> Self {
        Self { least: 0, most }
    }

    const fn exactly(number: u64) -> Self {
        Self {
            least: number,
            most: number,
        }
    }

    const fn shifted(self, direction: Direction, by: u16) -> Self {
        let Self { least, most } = self;
        match direction {
            Direction::Up => Self {
                least: least << by,
                most: most << by,
            },
            Direction::Down => Self {
                least: least >> by,
                most: most >> by,
            },
        }
    }

    /// Either of the two.
    fn or(self, other: Self) -> Self {
        Self {
            least: self.least.min(other.least),
            most: self.most.max(other.most),
        }
    }
}

#[derive(Clone, Copy)]
enum Lane {
    Plain(Op),
    /// The low bits of a value, as many as the bound has.
    Wrapped(ValueId, u64),
    /// One of the last two, as the test of the first two says.
    Chosen(Relation, [ValueId; 4]),
    Kept(Kept),
    /// A byte less a number, modulo 2^8.
    Past(ValueId, u64),
    Positive(ValueId, usize),
    Expand(ValueId, Pairing),
    /// A number that grows by one from each lane to the next.
    Ramp,
}

/// `term`, or one, where the test of `left` and `right` answers `when`, and
/// otherwise zero.
#[derive(Clone, Copy)]
struct Kept {
    relation: Relation,
    left: ValueId,
    right: ValueId,
    term: Option<ValueId>,
    when: bool,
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
    /// Where the index ends, each outside the loop.
    ends: Vec<ValueId>,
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
            (
                None,
                Some(Some(Kind::Index)),
                Some(Kind::Bytes(Held { most: 0..=255, .. }))
            ) | (Some(_), Some(Some(Kind::Scaled)) | None, Some(Kind::Float))
        )
    }

    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index] = *p.values(p.region(body).params) else {
            return None;
        };
        let rounds = Rounds::read(p, defs, body)?;
        let (&store, _) = *rounds.ops.last()?;
        if !rounds.state.is_empty() {
            return None;
        }
        Self::store(index, rounds.ends, store)
    }

    fn store(index: ValueId, ends: Vec<ValueId>, op: Op) -> Option<Self> {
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
            ends,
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

impl Map {
    fn read(p: &Program, defs: &Definitions<'_>, body: RegionId, batch: Batch) -> Option<Self> {
        let rounds = Rounds::read(p, defs, body)?;
        let walk = Walk::read(p, defs, body)?;
        if walk.format.is_some() && batch != Batch::Sixteen {
            return None;
        }
        let (_, ops) = rounds.ops.split_last()?;
        Self::scan(p, batch, walk, ops.iter().copied(), Beside::default())
    }

    fn scan<'a>(
        p: &Program,
        batch: Batch,
        walk: Walk,
        ops: impl IntoIterator<Item = (&'a Op, &'a [ValueId])>,
        beside: Beside<'_>,
    ) -> Option<Self> {
        let (mut map, kind) = Self::lanes_of(p, batch, walk, ops, beside)?;
        let arithmetic = |(op, _): &(Lane, ValueId)| {
            matches!(op, Lane::Plain(Op::Float { .. }) | Lane::Positive(..))
        };
        if map.reads.is_empty() && beside.ramps.is_empty()
            || !map.walk.accepts(&kind)
            || map.walk.format.is_some() && !map.lanes.iter().any(arithmetic)
        {
            return None;
        }
        map.check_strides(p, &kind)?;
        Some(map)
    }

    /// What each of `ops` is over a batch, unless one does not batch.
    fn lanes_of<'a>(
        p: &Program,
        batch: Batch,
        walk: Walk,
        ops: impl IntoIterator<Item = (&'a Op, &'a [ValueId])>,
        beside: Beside<'_>,
    ) -> Option<(Self, HashMap<ValueId, Kind>)> {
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
        (!map.walk.ends.iter().any(|end| kind.contains_key(end))).then_some((map, kind))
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
            None => bytes::classify(p, op, out, &self.walk, get)?,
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
            Kind::Bytes(held) => {
                Kind::Bytes(self.bytes(kind, op, held, word_limit(p.class(out)), out)?)
            }
            Kind::Float => {
                self.lanes.push((Lane::Plain(op), out));
                k
            }
            Kind::Past(..) | Kind::Test(..) => k,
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
        let one = b.constant(W, 1);
        let zero = b.constant(W, 0);
        let mut refused = vec![];
        let mut count = None;
        for &end in &self.walk.ends {
            let end = r.value(end);
            let left = b.binary_at(W, Binary::Sub, end, start);
            count = Some(count.map_or(left, |least| {
                let shorter = b.compare(Relation::Less, left, least);
                let shorter = b.convert(Class::fixed(1), shorter);
                b.select(shorter, left, least)
            }));
            refused.push(b.compare(Relation::Less, end, start));
            refused.push(b.compare(Relation::Equal, end, start));
            // A zip may compare a narrow index to a word length.
            if !b.class(end).fits(class, r.source().word()) {
                let cap = b.constant(W, word_limit(class));
                refused.push(b.compare(Relation::Less, cap, end));
            }
        }
        let count = count.expect("a loop that ends");
        // The scalar body must run at least once.
        let last = b.binary(Binary::Sub, count, one);
        let mask = b.constant(W, !(run - 1));
        let len = b.binary(Binary::And, last, mask);
        refused.push(b.compare(Relation::Equal, len, zero));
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
        match (&self.goal, self.format) {
            (Goal::Totals(run), _) => u64::try_from(run.totals.len()).unwrap_or(u64::MAX),
            (Goal::Map { .. }, Some(format)) => floats::lanes(format),
            (Goal::Map { .. }, None) => self.batch.bytes() / 8,
        }
    }

    /// A batch of a map.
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
    /// Past each address that is read, and past the one a map writes at.
    pub offset: Offset,
    pub steps: Vec<Step>,
    pub goal: Goal,
}

/// What becomes of the lanes.
#[derive(Clone, Debug)]
pub enum Goal {
    /// The lanes of the step `stored` are written, one after another, at
    /// `dest` past the index.
    Map {
        dest: ValueId,
        stored: usize,
    },
    Totals(Run),
}

/// Batches one after another whose lanes are taken together, all in the
/// region of the chunk.
#[derive(Clone, Debug)]
pub struct Run {
    /// The index that ends the run, a whole number of batches and at least
    /// one past the first.
    pub end: ValueId,
    /// Where each total is written, a word for each in order.
    pub into: ValueId,
    pub totals: Vec<Total>,
    /// The address of a word of 16 bits for each lane of a batch, counting
    /// down to one, where a total is of [`Taken::Prefixes`].
    pub weights: Option<ValueId>,
}

impl Run {
    /// Which total is the sum of the lanes `step` gives.
    ///
    /// # Panics
    /// Panics if none is, as one is where [`Taken::Prefixes`] is taken.
    #[must_use]
    pub fn sum_of(&self, step: usize) -> usize {
        (self.totals.iter())
            .position(|total| total.taken == Taken::Sum && total.step == step)
            .expect("a sum beside its prefixes")
    }
}

/// One number taken of the lanes `step` gives in every batch of a run.
#[derive(Clone, Copy, Debug)]
pub struct Total {
    pub taken: Taken,
    pub step: usize,
    /// The most a lane holds.
    pub most: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    Sum,
    /// The sum of the sums up to and including each lane. A total before it
    /// is the sum of the same step. No lane is above 2^15 - 1.
    Prefixes,
    /// The low 16 bits of the word written are the least or the most of the
    /// lanes, or all of them joined bit by bit. The others are anything.
    Least,
    Most,
    And,
    Or,
    Xor,
}

impl Program {
    #[must_use]
    pub fn byte_chunks(&self) -> &[Chunk] {
        &self.chunks
    }
}

impl Map {
    fn describe(&self, r: &Rebuild<'_>, index: ValueId, target: Target) -> Chunk {
        let (steps, stored) = self.steps(r, target.ramp, &[self.walk.stored]);
        Chunk {
            paired: self.paired,
            format: self.walk.format,
            batch: self.batch,
            index,
            offset: self.walk.offset,
            steps,
            goal: Goal::Map {
                dest: target.dest,
                stored: stored[0],
            },
        }
    }

    /// The steps of a batch, and which of them gives each of `wanted`.
    fn steps(
        &self,
        r: &Rebuild<'_>,
        ramp: Option<ValueId>,
        wanted: &[ValueId],
    ) -> (Vec<Step>, Vec<usize>) {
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
                Lane::Kept(kept) => steps.kept(kept),
                Lane::Past(byte, by) => steps.past(byte, by),
            };
            steps.ids.insert(out, id);
        }
        let wanted = wanted.iter().map(|value| steps.ids[value]).collect();
        (steps.written, wanted)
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
