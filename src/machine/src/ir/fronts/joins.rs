//! Combines a chain of joins of byte slices into one operation, if nothing
//! else reads the slices in between.

use std::cell::OnceCell;
use std::num::NonZeroU64;

use rustc_hash::FxHashMap as HashMap;

use super::super::natural::ReferenceCounts;
use super::super::ownership::{self, OwnedParameters, Unclaimed};
use super::super::rewrite::Rebuild;
use super::super::{
    Binary, BufferSlice, Builder, Class, Effects, FunctionId, Known, KnownLeaves, Op, Program,
    RegionId, Relation, ShapeId, TypeId, ValueId,
};
use super::decimal::{self, Decimal};
use super::signed::Signed;

/// The number of pieces from which it pays to add the routine that writes a
/// chain, in addition to the join routine. On wasm32, it is the number from
/// which a frame in linear memory pays.
pub(in crate::ir) const PAYING_PIECES: usize = 8;

#[derive(Default)]
pub(super) struct Joins {
    joined: HashMap<ValueId, Concat>,
    removed: HashMap<ValueId, ValueId>,
    decimals: HashMap<ValueId, Decimal>,
    short: HashMap<ValueId, Short>,
    singletons: HashMap<ValueId, ValueId>,
    decimal_length: Option<FunctionId>,
    prepared: HashMap<ValueId, BufferSlice>,
}

impl Joins {
    pub(super) fn of(
        source: &Program,
        uses: &[usize],
        sequence_limit: u64,
        word_bits: u16,
    ) -> Self {
        let mut joins = Self::default();
        let fixed = Fixed::new(source);
        for (region, _) in source.regions.iter_enumerated() {
            joins.region(
                source,
                uses,
                &fixed,
                region,
                sequence_limit,
                word_bits == 64,
            );
        }
        joins.keep_profitable(source, word_bits);
        joins
            .decimals
            .extend(joins.joined.values().flat_map(|concat| {
                concat.pieces.iter().filter_map(|piece| match *piece {
                    Piece::Decimal { part, decimal } => Some((part.buffer, decimal)),
                    _ => None,
                })
            }));
        joins
    }

    pub(super) fn needs_decimal_length(&self) -> bool {
        self.decimals
            .values()
            .any(|decimal| decimal.exact().is_none())
    }

    pub(super) const fn set_decimal_length(&mut self, length: FunctionId) {
        self.decimal_length = Some(length);
    }

    pub(super) fn signed(&self, results: &[ValueId]) -> Option<(Signed, FunctionId)> {
        let &[buffer, _, _] = results else {
            return None;
        };
        match self.decimals.get(&buffer)? {
            Decimal::Signed(signed) => Some((*signed, self.decimal_length?)),
            _ => None,
        }
    }

    pub(super) fn finish_signed(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder<'_>,
        results: &[ValueId],
        piece: BufferSlice,
    ) {
        self.prepared.insert(results[0], piece);
        let mask = b.constant(Class::Word, !super::super::sequence::DECIMAL_FLAGS);
        let length = b.binary(Binary::And, piece.len, mask);
        rebuild.stands_for(results[2], length);
    }

    pub(super) fn write_decimal(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder<'_>,
        results: &[ValueId],
    ) -> bool {
        let &[buffer, start, len] = results else {
            return false;
        };
        let Some(&decimal) = self.decimals.get(&buffer) else {
            let Some(short) = self.short.get(&buffer) else {
                return false;
            };
            short.replace(b, rebuild, BufferSlice::new(buffer, start, len));
            return true;
        };
        let value = |old| rebuild.value(old);
        let length = match decimal {
            Decimal::Word {
                value: magnitude, ..
            } => {
                if let Some(exact) = decimal.exact() {
                    b.constant(Class::Word, exact)
                } else {
                    let needs = self.decimal_length.expect("a decimal length routine");
                    let magnitude = b.convert(Class::Word, value(magnitude));
                    b.call_one(needs, &[magnitude])
                }
            }
            Decimal::Natural {
                formatter,
                number,
                seed,
            } => {
                let needs = self.decimal_length.expect("a decimal length routine");
                let piece =
                    decimal::prepare_natural(b, formatter, needs, value(number), value(seed));
                self.prepared.insert(buffer, piece);
                let mask = b.constant(Class::Word, !super::super::sequence::DECIMAL_TAG);
                b.binary(Binary::And, piece.len, mask)
            }
            Decimal::Signed(_) => return false,
        };
        rebuild.stands_for(len, length);
        true
    }

    pub(super) fn singleton(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        results: &[ValueId],
        shape: ShapeId,
    ) -> bool {
        let Some(&byte) = self.singletons.get(&results[0]) else {
            return false;
        };
        let Class::Buffer(ty) = r.source().class(results[0]) else {
            return false;
        };
        let table = literal(b, ty, shape, &(0..=255u8).collect::<Vec<_>>());
        let at = b.convert(Class::Word, r.value(byte));
        r.stands_for(results[0], table.buffer);
        r.stands_for(results[1], at);
        true
    }

    pub(super) fn is_empty(&self) -> bool {
        self.joined.is_empty() && self.short.is_empty() && self.singletons.is_empty()
    }

    pub(super) fn covers(&self, value: ValueId) -> bool {
        self.joined.contains_key(&value) || self.removed.contains_key(&value)
    }

    pub(super) fn write(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        if let Some(concat) = self.joined.get(&results[0]) {
            let mut dynamic = 0;
            let mut signed = false;
            let mut parts = Vec::with_capacity(concat.pieces.len());
            for (at, piece) in concat.pieces.iter().enumerate() {
                if let Piece::Decimal {
                    part,
                    decimal: Decimal::Natural { .. } | Decimal::Signed(_),
                } = piece
                {
                    dynamic |= 1 << at;
                    signed |= matches!(
                        piece,
                        Piece::Decimal {
                            decimal: Decimal::Signed(_),
                            ..
                        }
                    );
                    parts.push(self.prepared[&part.buffer]);
                } else {
                    parts.push(piece.write(rebuild, b, shape));
                }
            }
            let format = super::super::ConcatFormat::new(dynamic, signed, concat.maximum);
            let written = b.buffer_concat(&parts, shape, format);
            concat.keep_anchors(rebuild, b);
            let start = b.constant(Class::Word, 0);
            rebuild.stands_for(results[0], written);
            rebuild.stands_for(results[1], start);
            return true;
        }
        self.removed.contains_key(&results[0])
    }

    fn keep_profitable(&mut self, source: &Program, word_bits: u16) {
        if self.joined.is_empty() {
            return;
        }
        // On wasm32, each chain passes its pieces in a frame in linear memory,
        // which only pays for a long chain.
        //
        // Elsewhere, the cost is one routine that writes the pieces. If the
        // program needs the join routine anyway, only a long chain pays for a
        // second routine. Once the routine exists, short chains use it too.
        let pays = |concat: &Concat| concat.runs >= PAYING_PIECES;
        let written =
            word_bits != 32 && (self.joined.values().any(pays) || !self.keeps_join(source));
        if !written {
            self.joined.retain(|_, concat| pays(concat));
            self.removed.retain(|_, end| self.joined.contains_key(end));
        }
    }

    fn keeps_join(&self, source: &Program) -> bool {
        let prefixed: rustc_hash::FxHashSet<_> = self
            .joined
            .values()
            .flat_map(|concat| &concat.pieces)
            .filter_map(|piece| match piece {
                Piece::Decimal {
                    decimal: Decimal::Signed(signed),
                    ..
                } => Some(signed.prefix),
                _ => None,
            })
            .collect();
        // Joins of other shapes count too, because they can share the same
        // join routine.
        source
            .functions()
            .iter()
            .filter_map(super::super::Function::body)
            .flat_map(|body| source.walk_within(body))
            .any(|(op, results)| {
                matches!(*op, Op::BufferExtend { .. })
                    && !self.covers(results[0])
                    && !prefixed.contains(&results[0])
            })
    }

    fn region(
        &mut self,
        source: &Program,
        uses: &[usize],
        fixed: &Fixed<'_>,
        region: RegionId,
        sequence_limit: u64,
        decimal_words: bool,
    ) {
        if !source.walk(region).any(|(op, results)| match op {
            Op::BufferExtend { .. } => true,
            Op::BufferPush { .. } => uses[results[0].index()] > 1,
            Op::Call { function, .. } => source.function(*function).contract.prepends_decimal,
            _ => false,
        }) {
            return;
        }
        let mut scan = Scan::new(source, uses, decimal_words);
        for (&op, results) in source.walk(region) {
            if let Some(byte) = scan.shared_byte(op, results) {
                self.singletons.insert(results[0], byte);
            }
            scan.note(op, results, &mut self.short);
        }
        for end in scan.ends.iter().rev() {
            if self.removed.contains_key(&end.buffer) {
                continue;
            }
            let mut joined = Joined::default();
            for part in end.inputs {
                scan.collect(part, end.run, &mut joined);
            }
            if joined.parts.len() < 3 {
                continue;
            }
            for part in &joined.parts {
                if let Some(short) = scan.guarded.remove(&part.buffer) {
                    self.short.insert(part.buffer, short);
                }
            }
            if scan.needs_destination(&joined.parts, fixed) {
                self.record(&scan, end, joined, sequence_limit);
            }
        }
    }

    fn record(&mut self, scan: &Scan<'_>, end: &Join, joined: Joined, sequence_limit: u64) {
        let mut pieces = scan.coalesced(&joined.parts, end.run);
        keep_repeated_decimals(&mut pieces);
        let concat = Concat {
            pieces,
            runs: joined.parts.len(),
            maximum: scan.maximum(&joined.parts, sequence_limit, end.run),
        };
        self.removed
            .extend(joined.removed.into_iter().map(|part| (part, end.buffer)));
        self.joined.insert(end.buffer, concat);
    }
}

struct Concat {
    pieces: Vec<Piece>,
    runs: usize,
    maximum: Option<NonZeroU64>,
}

impl Concat {
    fn keep_anchors(&self, rebuild: &Rebuild<'_>, b: &mut Builder<'_>) {
        for piece in &self.pieces {
            if let Piece::Borrowed {
                anchor: Some(address),
                ..
            } = piece
            {
                b.keep(rebuild.value(*address));
            }
        }
    }
}

enum Piece {
    Borrowed {
        part: BufferSlice,
        anchor: Option<ValueId>,
    },
    Static {
        ty: TypeId,
        bytes: Box<[u8]>,
    },
    Decimal {
        part: BufferSlice,
        decimal: Decimal,
    },
}

fn keep_repeated_decimals(pieces: &mut [Piece]) {
    let mut counts = HashMap::<_, usize>::default();
    for piece in &*pieces {
        if let Piece::Decimal {
            decimal: Decimal::Natural { number, .. },
            ..
        } = piece
        {
            *counts.entry(*number).or_default() += 1;
        }
    }
    // A formatter call whose digits are used more than once is kept, so that
    // the number is only formatted once.
    for piece in pieces {
        if let Piece::Decimal {
            part,
            decimal: Decimal::Natural { number, .. },
        } = piece
            && counts[number] > 1
        {
            *piece = Piece::Borrowed {
                part: *part,
                anchor: None,
            };
        }
    }
}

impl Piece {
    fn write(&self, rebuild: &Rebuild<'_>, b: &mut Builder<'_>, shape: ShapeId) -> BufferSlice {
        let value = |old| rebuild.value(old);
        match self {
            Self::Borrowed { part, .. } => {
                BufferSlice::new(value(part.buffer), value(part.start), value(part.len))
            }
            Self::Static { ty, bytes } => literal(b, *ty, shape, bytes),
            Self::Decimal {
                part,
                decimal: Decimal::Word {
                    value: magnitude, ..
                },
            } => {
                let magnitude = b.convert(Class::Word, value(*magnitude));
                let start = b.constant(Class::Word, 0);
                BufferSlice::new(magnitude, start, value(part.len))
            }
            Self::Decimal { .. } => unreachable!("a prepared decimal has a conditional owner"),
        }
    }
}

/// A decimal below 100, whose digits can be a slice of a constant table even
/// if it isn't part of a join. If larger numbers are possible, `fallback`
/// formats them.
struct Short {
    value: ValueId,
    ty: TypeId,
    shape: ShapeId,
    digits: Option<u64>,
    fallback: Option<Formatter>,
}

struct Formatter {
    function: FunctionId,
    args: super::super::Range,
}

impl Short {
    fn replace(&self, b: &mut Builder<'_>, rebuild: &Rebuild<'_>, old: BufferSlice) {
        let n = rebuild.value(self.value);
        let part = if let Some(Formatter { function, args }) = &self.fallback {
            let limit = b.constant(Class::Word, 100);
            let small = b.compare(Relation::Less, n, limit);
            let classes = [old.buffer, old.start, old.len].map(|v| rebuild.source().class(v));
            let values = b.if_(
                small,
                &classes,
                |b| {
                    let piece = self.write(b, n);
                    let len = b.convert(classes[2], piece.len);
                    b.yield_(&[piece.buffer, piece.start, len]);
                },
                |b| {
                    let long = b.call(*function, &rebuild.args(*args));
                    b.yield_(&long);
                },
            );
            BufferSlice::read(&values)
        } else {
            self.write(b, n)
        };
        rebuild.stands_for(old.buffer, part.buffer);
        rebuild.stands_for(old.start, part.start);
        rebuild.stands_for(old.len, part.len);
    }

    fn write(&self, b: &mut Builder<'_>, value: ValueId) -> BufferSlice {
        let n = b.convert(Class::Word, value);
        let one = b.constant(Class::Word, 1);
        if self.digits == Some(1) {
            let table = literal(b, self.ty, self.shape, b"0123456789");
            return BufferSlice::new(table.buffer, n, one);
        }
        let pairs: Vec<_> = (0..100u8)
            .flat_map(|i| [b'0' + i / 10, b'0' + i % 10])
            .collect();
        let table = literal(b, self.ty, self.shape, &pairs);
        let offset = b.binary(Binary::Add, n, n);
        let two = b.constant(Class::Word, 2);
        if self.digits == Some(2) {
            return BufferSlice::new(table.buffer, offset, two);
        }
        // A number below ten is stored with a leading zero, so its slice
        // starts one byte later.
        let ten = b.constant(Class::Word, 10);
        let skip = b.compare(Relation::Less, n, ten);
        let start = b.binary(Binary::Add, offset, skip);
        let len = b.binary(Binary::Sub, two, skip);
        let len = b.convert(
            Class::Bounded(barb::Bounds {
                low: 1,
                high: Some(2),
            }),
            len,
        );
        BufferSlice::new(table.buffer, start, len)
    }
}

fn literal(b: &mut Builder<'_>, ty: TypeId, shape: ShapeId, bytes: &[u8]) -> BufferSlice {
    let count = u32::try_from(bytes.len()).expect("a short literal");
    let buffer = b.known(
        Known {
            tag: None,
            shape,
            count,
            leaves: KnownLeaves::Numbers {
                bytes: bytes.into(),
                width: 1,
            },
        },
        ty,
    );
    let start = b.constant(Class::Word, 0);
    let len = b.constant(Class::Word, u64::from(count));
    BufferSlice::new(buffer, start, len)
}

#[derive(Default)]
struct Joined {
    parts: Vec<BufferSlice>,
    removed: Vec<ValueId>,
}

struct Join {
    buffer: ValueId,
    start: ValueId,
    inputs: [BufferSlice; 2],
    run: usize,
}

struct Scan<'a> {
    source: &'a Program,
    uses: &'a [usize],
    wrote: HashMap<ValueId, Op>,
    decimals: HashMap<ValueId, WrittenDecimal>,
    decimal_words: bool,
    guarded: HashMap<ValueId, Short>,
    ends: Vec<Join>,
    run: usize,
}

struct WrittenDecimal {
    bytes: BufferSlice,
    decimal: Decimal,
    run: usize,
}

impl<'a> Scan<'a> {
    fn new(source: &'a Program, uses: &'a [usize], decimal_words: bool) -> Self {
        Self {
            source,
            uses,
            wrote: HashMap::default(),
            decimals: HashMap::default(),
            decimal_words,
            guarded: HashMap::default(),
            ends: Vec::new(),
            run: 0,
        }
    }

    // If a list of one byte is used more than once, it can be a slice of a
    // constant table. Otherwise it is better to push the byte directly into
    // its destination.
    fn shared_byte(&self, op: Op, results: &[ValueId]) -> Option<ValueId> {
        let Op::BufferPush { shape, operands } = op else {
            return None;
        };
        let &[_, _, len, byte] = self.source.values(operands) else {
            return None;
        };
        (self.uses[results[0].index()] > 1
            && self.source.shaped(shape) == [Class::fixed(8)]
            && self.number(len) == Some(0)
            && self.source.class(byte) == Class::fixed(8)
            && self.number(byte).is_none())
        .then_some(byte)
    }

    fn note(&mut self, op: Op, results: &[ValueId], short: &mut HashMap<ValueId, Short>) {
        match op {
            Op::BufferExtend { operands, shape } if super::byte_shape(self.source, shape) => {
                let inputs = self.source.values(operands);
                self.ends.push(Join {
                    buffer: results[0],
                    start: results[1],
                    inputs: [BufferSlice::read(inputs), BufferSlice::read(&inputs[3..])],
                    run: self.run,
                });
            }
            _ if observable(self.source, op) => self.run += 1,
            _ => {}
        }
        self.note_call(op, results, short);
        if self.decimal_words
            && let Op::If {
                then_region,
                else_region,
                ..
            } = op
            && let &[buffer, start, len] = results
            && let Some(signed) = Signed::read(self.source, self.uses, then_region, else_region)
        {
            self.decimals.insert(
                buffer,
                WrittenDecimal {
                    bytes: BufferSlice::new(buffer, start, len),
                    decimal: Decimal::Signed(signed),
                    run: self.run,
                },
            );
        }
        self.wrote.extend(results.iter().map(|&value| (value, op)));
    }

    fn note_call(&mut self, op: Op, results: &[ValueId], short: &mut HashMap<ValueId, Short>) {
        if let Op::Call { function, args, .. } = op
            && self.source.function(function).contract.prepends_decimal
            && let Some(written) = self.decimal_call(function, args, results)
        {
            if let Some(piece) = self.short(&written, args, function) {
                let table = if piece.fallback.is_some() {
                    &mut self.guarded
                } else {
                    short
                };
                table.insert(written.bytes.buffer, piece);
            }
            if self.decimal_words {
                self.decimals.insert(written.bytes.buffer, written);
            }
        }
    }

    fn short(
        &self,
        written: &WrittenDecimal,
        args: super::super::Range,
        function: FunctionId,
    ) -> Option<Short> {
        let Decimal::Word { value, high, low } = written.decimal else {
            return None;
        };
        if high > 99 && (low > 9 || !self.decimal_words) {
            return None;
        }
        let Class::Buffer(ty) = self.source.class(written.bytes.buffer) else {
            return None;
        };
        let seed = self.source.values(args)[1];
        let &Op::BufferEmpty { shape } = self.wrote.get(&seed)? else {
            return None;
        };
        super::byte_shape(self.source, shape).then_some(Short {
            value,
            ty,
            shape,
            digits: written.decimal.exact(),
            fallback: (high > 99).then_some(Formatter { function, args }),
        })
    }

    fn decimal_call(
        &self,
        formatter: FunctionId,
        args: super::super::Range,
        results: &[ValueId],
    ) -> Option<WrittenDecimal> {
        let &[number, seed, start, len] = self.source.values(args) else {
            return None;
        };
        let &[buffer, front, digits] = results else {
            return None;
        };
        if !matches!(self.wrote.get(&seed), Some(Op::BufferEmpty { .. }))
            || self.number(start) != Some(0)
            || self.number(len) != Some(0)
        {
            return None;
        }
        let value = match (self.source.class(number), self.wrote.get(&number)) {
            (Class::Natural, Some(Op::Convert { value })) => *value,
            _ => number,
        };
        let decimal = if let Some(bounds) = self.source.class(value).facts()
            && let Some(high) = bounds.high
        {
            Decimal::Word {
                value,
                low: bounds.low,
                high,
            }
        } else if self.source.class(number) == Class::Natural {
            Decimal::Natural {
                formatter,
                number,
                seed,
            }
        } else {
            return None;
        };
        Some(WrittenDecimal {
            bytes: BufferSlice::new(buffer, front, digits),
            decimal,
            run: self.run,
        })
    }

    fn decimal(&self, part: BufferSlice, run: usize) -> Option<Decimal> {
        let written = self.decimals.get(&part.buffer)?;
        // A length that was converted to its known bounds is still the same
        // length. Such conversions appear when the code reads a field of a
        // `Result` without building it.
        let len = match self.wrote.get(&part.len) {
            Some(&Op::Convert { value }) => value,
            _ => part.len,
        };
        // The length can also be a constant, if the number of digits is known.
        let whole = written.bytes.len == len
            || written
                .decimal
                .exact()
                .is_some_and(|len| self.number(part.len) == Some(len));
        (written.run == run
            && written.bytes.start == part.start
            && whole
            && self.uses[part.buffer.index()] == 1
            && self.uses[part.start.index()] == 1)
            .then_some(written.decimal)
    }

    fn collect(&self, part: BufferSlice, run: usize, joined: &mut Joined) {
        let Some(earlier) = self.child(part, run).filter(|_| joined.removed.len() < 15) else {
            joined.parts.push(part);
            return;
        };
        joined.removed.push(part.buffer);
        for input in earlier.inputs {
            self.collect(input, run, joined);
        }
    }

    fn child(&self, part: BufferSlice, run: usize) -> Option<&Join> {
        let index = self
            .ends
            .binary_search_by_key(&part.buffer, |join| join.buffer)
            .ok()?;
        let join = &self.ends[index];
        if join.run != run
            || join.start != part.start
            || [part.buffer, part.start]
                .iter()
                .any(|value| self.uses[value.index()] != 1)
        {
            return None;
        }
        let [a, b] = join.inputs.map(|input| input.len);
        let sum = match self.wrote.get(&part.len) {
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) => [*left, *right] == [a, b] || [*right, *left] == [a, b],
            Some(Op::Constant { value }) => {
                self.number(a)
                    .zip(self.number(b))
                    .and_then(|(a, b)| a.checked_add(b))
                    == Some(*value)
            }
            _ => false,
        };
        sum.then_some(join)
    }

    // Returns whether the chain should be written to a new buffer. The first
    // operand can't grow in place if it is a literal, if the chain uses it
    // again, or if something else keeps it.
    //
    // Otherwise the join should extend the first operand, which is often a
    // list that a loop builds up.
    fn needs_destination(&self, parts: &[BufferSlice], fixed: &Fixed<'_>) -> bool {
        let first = parts[0].buffer;
        (matches!(self.wrote.get(&first), Some(Op::Known(_)))
            || parts[1..].iter().any(|part| part.buffer == first)
            || fixed.holds(first))
            && parts.iter().any(|part| {
                matches!(self.wrote.get(&part.buffer), Some(Op::Known(_)))
                    && self.number(part.len).is_some_and(|n| n > 0)
            })
    }

    fn coalesced(&self, parts: &[BufferSlice], run: usize) -> Vec<Piece> {
        let mut parts = parts.iter().copied().peekable();
        let mut pieces = Vec::new();
        while let Some(part) = parts.next() {
            let following = |part: &BufferSlice| self.literal(*part);
            if let Some((first, second)) = self.literal(part).zip(parts.peek().and_then(following))
                && first.len() + second.len() <= 16
            {
                let Class::Buffer(ty) = self.source.class(part.buffer) else {
                    unreachable!("a constant byte slice has a buffer");
                };
                let mut bytes = [first, second].concat();
                parts.next();
                while let Some(next) = parts.peek().and_then(following)
                    && bytes.len() + next.len() <= 16
                {
                    bytes.extend_from_slice(next);
                    parts.next();
                }
                pieces.push(Piece::Static {
                    ty,
                    bytes: bytes.into(),
                });
            } else if let Some(decimal) = self.decimal(part, run) {
                pieces.push(Piece::Decimal { part, decimal });
            } else {
                let anchor = self.copy_address(part.buffer);
                pieces.push(Piece::Borrowed { part, anchor });
            }
        }
        pieces
    }

    /// Returns the value that owns the bytes of a temporary copy. Legalization
    /// may replace the copy with a view of these bytes, so the owner has to
    /// stay alive until they are written.
    fn copy_address(&self, buffer: ValueId) -> Option<ValueId> {
        let &Op::Call { function, args, .. } = self.wrote.get(&buffer)? else {
            return None;
        };
        self.source
            .function(function)
            .contract
            .bounded_copy
            .then(|| self.source.values(args)[0])
    }

    fn literal(&self, part: BufferSlice) -> Option<&[u8]> {
        let Op::Known(id) = *self.wrote.get(&part.buffer)? else {
            return None;
        };
        let known = self.source.known(id);
        let KnownLeaves::Numbers { bytes, width: 1 } = &known.leaves else {
            return None;
        };
        let count = u64::from(known.count);
        (matches!(count, 1..=16)
            && self.number(part.start) == Some(0)
            && self.number(part.len) == Some(count))
        .then_some(bytes.as_ref())
    }

    fn number(&self, value: ValueId) -> Option<u64> {
        match self.wrote.get(&value) {
            Some(Op::Constant { value }) => Some(*value),
            _ => None,
        }
    }

    fn maximum(
        &self,
        parts: &[BufferSlice],
        sequence_limit: u64,
        run: usize,
    ) -> Option<NonZeroU64> {
        parts
            .iter()
            .try_fold(0u64, |sum, part| {
                let maximum = self
                    .number(part.len)
                    .or_else(|| self.decimal(*part, run).and_then(Decimal::maximum))
                    .unwrap_or(sequence_limit);
                sum.checked_add(maximum)
            })
            .and_then(NonZeroU64::new)
    }
}

/// Finds the buffers that a join can never grow in place: those laid out
/// before the program runs, and those borrowed from a value that is used for
/// longer.
///
/// The analysis covers the whole program, so it only runs when the first chain
/// needs it.
struct Fixed<'a> {
    source: &'a Program,
    unclaimed: OnceCell<Unclaimed>,
}

impl<'a> Fixed<'a> {
    const fn new(source: &'a Program) -> Self {
        Self {
            source,
            unclaimed: OnceCell::new(),
        }
    }

    fn holds(&self, buffer: ValueId) -> bool {
        let unclaimed = self.unclaimed.get_or_init(|| {
            let owned = OwnedParameters::of(self.source, ReferenceCounts::Calls);
            let borrows = ownership::Borrows::of(self.source, &owned);
            let immortal = super::super::legalize::immortal(self.source);
            Unclaimed::of(self.source, &owned, &borrows, immortal)
        });
        unclaimed.is_borrowed(buffer) || unclaimed.is_immortal(buffer)
    }
}

pub(in crate::ir) fn observable(source: &Program, op: Op) -> bool {
    let reads_effect = |region| {
        source
            .walk_within(region)
            .any(|(&op, _)| effect_here(source, op))
    };
    match op {
        Op::If {
            then_region,
            else_region,
            ..
        } => reads_effect(then_region) || reads_effect(else_region),
        Op::Loop { body, .. } => reads_effect(body),
        _ => effect_here(source, op),
    }
}

fn effect_here(source: &Program, op: Op) -> bool {
    match op {
        Op::Call { function, .. } => {
            let contract = &source.function(function).contract;
            contract.effects == Effects::Observable && !contract.bounded_copy
        }
        Op::Block { block, .. } => block.writes(),
        Op::Store { .. } | Op::Claim { .. } | Op::Release { .. } => true,
        _ => false,
    }
}

/// Finds each decimal whose digits are only used by the append directly after
/// it, and returns the number to format by the buffer of digits. The append
/// can then write the digits itself.
///
/// This runs again after claims are placed, to be sure that nothing else uses
/// the buffer or its start. The number must be small enough to be an immediate
/// natural, so that leaving out the formatter doesn't leave out the release of
/// a large one.
pub(super) fn decimal_appends(source: &Program) -> HashMap<ValueId, ValueId> {
    let mut found = HashMap::default();
    let formats = |op: &Op| matches!(*op, Op::Call {function, ..} if source.function(function).contract.prepends_decimal);
    if !source
        .functions()
        .iter()
        .any(|f| f.contract.prepends_decimal)
    {
        return found;
    }
    let uses = source.use_counts();
    for (region, _) in source.regions.iter_enumerated() {
        if !source.walk(region).any(|(op, _)| formats(op)) {
            continue;
        }
        let mut scan = Scan::new(source, &uses, true);
        let mut last = None;
        for (op, results) in source.walk(region) {
            if let Op::BufferExtend { operands, shape } = *op
                && super::byte_shape(source, shape)
                && let part = BufferSlice::read(&source.values(operands)[3..])
                && last == Some(part.buffer)
                && let Some(Decimal::Word { value, high, .. }) = scan.decimal(part, scan.run)
                && i64::try_from(high).is_ok()
            {
                found.insert(part.buffer, value);
            }
            last = None;
            if let Op::Call { function, args, .. } = *op
                && formats(op)
                && let Some(written) = scan.decimal_call(function, args, results)
            {
                last = Some(written.bytes.buffer);
                scan.decimals.insert(written.bytes.buffer, written);
            }
            scan.wrote.extend(results.iter().map(|&v| (v, *op)));
        }
    }
    found
}
