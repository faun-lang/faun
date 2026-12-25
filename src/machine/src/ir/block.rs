//! Operations on runs of bytes: a copy, fill, comparison or search as one
//! [`super::Op::Block`].
//!
//! Targets with string, bulk or wide instructions select the operation
//! directly. For other targets, [`expand_blocks`] writes it out as loops.
//! Passes treat a copy or a fill as a store to its whole run, and the other
//! operations as loads.
//!
//! The operation only moves bytes. To copy elements that hold claims,
//! `seq.copy` copies the bytes and then walks over the elements to take their
//! claims.

use super::polynomial::Polynomial;
use super::program::Convertible;
use super::{
    Binary, Builder, Class, Direction, FunctionId, Offset, Op, Program, Relation, ValueId, Width,
};

/// The block operations that a target selects itself. The rest are written out
/// as loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Native {
    /// Where copies and fills go, if the target selects them.
    pub moves: Option<Placement>,
    pub searches: bool,
    /// [`BlockKind::Remainder`], for a program that first asks
    /// [`crate::platform::CARRYLESS_AVAILABLE`].
    pub remainders: bool,
}

impl Native {
    pub const NOTHING: Self = Self {
        moves: None,
        searches: false,
        remainders: false,
    };

    /// Copies and fills.
    #[must_use]
    pub const fn moving(placement: Placement) -> Self {
        Self {
            moves: Some(placement),
            searches: false,
            remainders: false,
        }
    }

    /// Copies, fills and searches.
    #[must_use]
    pub const fn moves_and_searches(placement: Placement) -> Self {
        Self {
            moves: Some(placement),
            searches: true,
            remainders: false,
        }
    }
}

/// Where to put a copy or fill whose count isn't known to be short.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    /// At each use, for a target that needs only a few instructions.
    Inline,
    /// In one routine that every use calls. The instructions are so long that
    /// writing them at every use would grow an image by a tenth.
    Shared,
}

/// Returns whether a copy or fill of `bytes` bytes is written as loads and
/// stores.
#[must_use]
pub fn is_short(bytes: u64, word_bits: u16) -> bool {
    bytes <= 2 * u64::from(word_bits / 8)
}

/// Writes out the block operations that the target doesn't select as loops.
/// They go a word at a time if `words` allows it.
#[must_use]
pub fn expand_blocks(program: &Program, native: Native, words: Words) -> Program {
    let mut expanded = program.clone();
    expand_owned(&mut expanded, native, words, barb::Counts::NONE);
    expanded
}

pub(crate) fn expand_owned(
    program: &mut Program,
    native: Native,
    words: Words,
    counts: barb::Counts,
) {
    let mut shared = SharedComparison::needed(program, words);
    let select = |p: &Program, op| written_out(p, op, native, words);
    Builder::expand(program, select, |b, (block, args, bytes)| {
        if let Some(bytes) = bytes {
            short(b, block, args, words, bytes);
            None
        } else if block.kind == BlockKind::Equal
            && let Some(same) = short_equality(b, args, words)
        {
            Some(same)
        } else if let Some(shared) = &mut shared
            && matches!(block.kind, BlockKind::Equal | BlockKind::Difference)
        {
            Some(shared.compare(b, &args, block.kind, counts))
        } else {
            write_out(b, block, args, words, counts)
        }
    });
}

/// Returns `op` and its arguments if it has to be written out. The byte count
/// is given only for a short copy or fill on a target that selects longer ones.
fn written_out(
    p: &Program,
    op: Op,
    native: Native,
    words: Words,
) -> Option<(Block, [ValueId; 3], Option<u64>)> {
    let Op::Block { block, operands } = op else {
        return None;
    };
    let &[first, second, third] = p.values(operands) else {
        panic!("three block operands")
    };
    let args = [first, second, third];
    let selected = match block.kind {
        BlockKind::Find(_) => native.searches,
        BlockKind::Remainder(_) => native.remainders,
        _ => false,
    };
    if selected {
        return None;
    }
    let short = if native.moves.is_some() && block.writes() {
        let Some(Convertible::Constant(bytes)) = p.convertible[block_count(block, args)] else {
            return None;
        };
        if bytes > 2 * words.bytes() {
            return None;
        }
        Some(bytes)
    } else {
        None
    };
    Some((block, args, short))
}

struct SharedComparison {
    words: Words,
    difference: Option<FunctionId>,
}

impl SharedComparison {
    fn needed(program: &Program, words: Words) -> Option<Self> {
        let shared_comparison = matches!(words, Words::Anywhere { word_bits: 32 | 64 })
            && [BlockKind::Equal, BlockKind::Difference]
                .iter()
                .all(|&kind| {
                    program
                        .ops
                        .iter()
                        .any(|op| matches!(op, Op::Block { block, .. } if block.kind == kind))
                });
        shared_comparison.then_some(Self {
            words,
            difference: None,
        })
    }

    fn compare(
        &mut self,
        b: &mut Builder,
        operands: &[ValueId],
        kind: BlockKind,
        counts: barb::Counts,
    ) -> ValueId {
        let difference = *self.difference.get_or_insert_with(|| {
            let words = self.words;
            b.define_routine(
                "block.difference",
                &[Class::Address, Class::Address, Class::Word],
                &[Class::Word],
                |b, args| {
                    let index = search(
                        b,
                        Scan::Difference(args[0], args[1]),
                        args[2],
                        words,
                        counts,
                    );
                    b.ret(&[index]);
                },
            )
        });
        let at = b.call_one(difference, operands);
        if kind == BlockKind::Equal {
            b.compare(Relation::Equal, at, operands[2])
        } else {
            at
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub kind: BlockKind,
    /// The addresses and the count of bytes are multiples of this width.
    pub unit: Width,
}

/// The comments list the operands of each kind in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BlockKind {
    /// `(source, destination, bytes)`.
    Copy(Overlap),
    /// `(destination, bytes, byte)`.
    Fill,
    /// `(left, right, bytes)`. Returns the index of the first byte that
    /// differs, or `bytes` if none does.
    Difference,
    /// `(left, right, bytes)`. Returns one if the bytes are equal, and
    /// otherwise zero.
    Equal,
    /// `(start, bytes, byte)`. Returns the index of the first byte that matches
    /// `byte`, or `bytes` if none does.
    Find(Match),
    /// `(start, bytes, register)`. Returns the register of a cyclic redundancy
    /// check after it takes the bytes.
    Remainder(Polynomial),
}

/// The test that a search applies to each byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Match {
    Equal,
    /// The byte is greater than the operand, which must be below 128. A search
    /// for a byte outside ASCII uses 127.
    Above,
    /// The byte is in a set. The operand isn't read.
    Among(barb::ByteSet),
    /// The byte equals the operand's low byte, and the byte after it equals the
    /// operand's high byte.
    Pair,
}

impl Match {
    /// Returns the simplest match for the bytes of `set`, and its operand.
    pub(super) fn among(set: barb::ByteSet) -> (Self, u8) {
        match *set.runs() {
            [barb::ByteRun { low, high }] if low == high => (Self::Equal, low),
            [barb::ByteRun { low, high: u8::MAX }] if low > 0 => (Self::Above, low - 1),
            _ => (Self::Among(set), 0),
        }
    }
}

/// The ways that the source and destination of a copy can overlap.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Overlap {
    Disjoint,
    /// Disjoint runs at most 16 bytes long.
    DisjointShort,
    /// The destination is at or below the source. Bytes are copied from the
    /// lowest up, so a run can move towards the front of its buffer.
    Downward,
}

impl std::fmt::Display for Block {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let kind = match self.kind {
            BlockKind::Copy(Overlap::Disjoint) => "copy",
            BlockKind::Copy(Overlap::DisjointShort) => "copy_short",
            BlockKind::Copy(Overlap::Downward) => "copy_down",
            BlockKind::Fill => "fill",
            BlockKind::Difference => "difference",
            BlockKind::Equal => "equal",
            BlockKind::Find(Match::Equal) => "find",
            BlockKind::Find(Match::Above) => "find_above",
            BlockKind::Find(Match::Pair) => "find_pair",
            BlockKind::Remainder(divisor) => {
                return write!(formatter, "remainder {:#x}", divisor.bits());
            }
            BlockKind::Find(Match::Among(set)) => {
                formatter.write_str("find_among")?;
                for run in set.runs() {
                    write!(formatter, " {}..{}", run.low, run.high)?;
                }
                return Ok(());
            }
        };
        match self.unit {
            Width::Byte => formatter.write_str(kind),
            unit => write!(formatter, "{kind}.{unit:?}"),
        }
    }
}

impl Block {
    #[must_use]
    pub const fn new(kind: BlockKind) -> Self {
        Self {
            kind,
            unit: Width::Byte,
        }
    }

    #[must_use]
    pub const fn operand_classes(self) -> [Class; 3] {
        const BYTE: Class = Class::fixed(8);
        match self.kind {
            BlockKind::Copy(_) | BlockKind::Difference | BlockKind::Equal => {
                [Class::Address, Class::Address, Class::Word]
            }
            BlockKind::Find(Match::Pair) => [Class::Address, Class::Word, Class::fixed(16)],
            BlockKind::Remainder(_) => [Class::Address, Class::Word, Class::fixed(64)],
            BlockKind::Fill | BlockKind::Find(_) => [Class::Address, Class::Word, BYTE],
        }
    }

    #[must_use]
    pub const fn result(self) -> Option<Class> {
        match self.kind {
            BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) => Some(Class::Word),
            BlockKind::Remainder(_) => Some(Class::fixed(64)),
            BlockKind::Copy(_) | BlockKind::Fill => None,
        }
    }

    #[must_use]
    pub const fn writes(self) -> bool {
        matches!(self.kind, BlockKind::Copy(_) | BlockKind::Fill)
    }

    /// Returns the position of the operand that holds the count of bytes.
    #[must_use]
    pub const fn count_operand(self) -> usize {
        match self.kind {
            BlockKind::Copy(_) | BlockKind::Difference | BlockKind::Equal => 2,
            BlockKind::Fill | BlockKind::Find(_) | BlockKind::Remainder(_) => 1,
        }
    }
}

fn write_out(
    b: &mut Builder<'_>,
    block: Block,
    [first, second, third]: [ValueId; 3],
    words: Words,
    counts: barb::Counts,
) -> Option<ValueId> {
    match block.kind {
        BlockKind::Copy(_) => {
            copy(b, [first, second], third, words);
            None
        }
        BlockKind::Fill => {
            fill(b, first, second, third);
            None
        }
        BlockKind::Difference => Some(search(
            b,
            Scan::Difference(first, second),
            third,
            words,
            counts,
        )),
        BlockKind::Equal => Some(equal(b, [first, second], third, words)),
        BlockKind::Find(Match::Pair) => Some(find_pair(b, first, second, third, words, counts)),
        BlockKind::Find(matching) => Some(search(
            b,
            Scan::Find(first, third, matching),
            second,
            words,
            counts,
        )),
        BlockKind::Remainder(divisor) => Some(remainder(b, divisor, first, second, third)),
    }
}

/// Divides a run of bytes a bit at a time.
fn remainder(
    b: &mut Builder<'_>,
    divisor: Polynomial,
    start: ValueId,
    bytes: ValueId,
    register: ValueId,
) -> ValueId {
    const REGISTER: Class = Class::fixed(64);
    let zero = b.constant(Class::Word, 0);
    let start = b.convert(Class::Word, start);
    let register = b.convert(REGISTER, register);
    let all = b.loop_(&[zero, register], &[REGISTER], |b, args| {
        let [index, register] = *args else {
            unreachable!("an index and a register")
        };
        let done = b.compare(Relation::Equal, index, bytes);
        b.exit_if(done, |b| b.break_(&[register]));
        let at = b.binary(Binary::Add, start, index);
        let at = b.convert(Class::Address, at);
        let byte = b.load(Width::Byte, at, Offset::Bytes(0));
        let byte = b.convert(REGISTER, byte);
        let mut register = b.binary_at(REGISTER, Binary::Xor, register, byte);
        let one = b.constant(REGISTER, 1);
        let bits = b.constant(REGISTER, divisor.bits());
        for _ in 0..8 {
            let low = b.binary_at(REGISTER, Binary::And, register, one);
            let carry = b.binary_at(REGISTER, Binary::Mul, low, bits);
            let halved = b.shift(REGISTER, Direction::Down, register, 1);
            register = b.binary_at(REGISTER, Binary::Xor, halved, carry);
        }
        let next = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, index, next);
        b.continue_(&[next, register]);
    });
    all[0]
}

/// Writes a copy or fill of at most two words as one or two loads and stores.
/// The two pieces can overlap. This is shorter than the setup of a loop or a
/// string instruction.
fn short(
    b: &mut Builder<'_>,
    block: Block,
    [first, second, third]: [ValueId; 3],
    words: Words,
    bytes: u64,
) {
    let Some((width, piece)) = piece(bytes, words.bytes()) else {
        return;
    };
    let starts = [0, bytes - piece];
    let pieces = if piece == bytes {
        &starts[..1]
    } else {
        &starts[..]
    };
    let (to, values) = match block.kind {
        BlockKind::Copy(_) => {
            let values: Vec<_> = pieces
                .iter()
                .map(|&at| b.load(width, first, Offset::Bytes(offset_of(at))))
                .collect();
            (second, values)
        }
        BlockKind::Fill => {
            let byte = b.convert(Class::Word, third);
            let ones = b.constant(Class::Word, ones_of(piece));
            let repeated = b.binary(Binary::Mul, byte, ones);
            (first, vec![repeated; pieces.len()])
        }
        BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) | BlockKind::Remainder(_) => {
            unreachable!("only copies and fills are short")
        }
    };
    for (&at, value) in pieces.iter().zip(values) {
        b.store(width, to, Offset::Bytes(offset_of(at)), value);
    }
}

const fn block_count(block: Block, operands: [ValueId; 3]) -> ValueId {
    operands[block.count_operand()]
}

/// Returns the widest piece, up to a word, that covers `bytes` when used once
/// or twice, and its size. Returns `None` for an empty run.
fn piece(bytes: u64, word: u64) -> Option<(Width, u64)> {
    let widths = [
        (Width::Byte, 1),
        (Width::Bits16, 2),
        (Width::Bits32, 4),
        (Width::Word, word),
    ];
    widths
        .into_iter()
        .rev()
        .filter(|&(_, piece)| piece <= word && piece <= bytes)
        .find(|&(_, piece)| 2 * piece >= bytes)
}

fn ones_of(bytes: u64) -> u64 {
    (0..bytes).fold(0, |ones, _| ones << 8 | 1)
}

fn offset_of(at: u64) -> i32 {
    i32::try_from(at).expect("an offset within two words")
}

/// The width of a target's word and whether loads of one must be aligned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Words {
    /// A word can be loaded from any address.
    Anywhere { word_bits: u16 },
    /// Only aligned addresses can be loaded, so a copy tests its addresses
    /// first.
    Aligned { word_bits: u16 },
}

impl Words {
    fn bytes(self) -> u64 {
        match self {
            Self::Anywhere { word_bits } | Self::Aligned { word_bits } => u64::from(word_bits / 8),
        }
    }
}

/// Writes a word loop and then a byte loop. Both go from the lowest byte up,
/// which an overlapping [`Overlap::Downward`] copy needs.
fn copy(b: &mut Builder<'_>, [source, dest]: [ValueId; 2], bytes: ValueId, words: Words) {
    let word = words.bytes();
    let zero = b.constant(Class::Word, 0);
    let whole = b.constant(Class::Word, word);
    // These are computed in the class of a word. The class of `bytes` may hold
    // only a known count, which these values aren't.
    let tail = b.binary_at(Class::Word, Binary::Mod, bytes, whole);
    let whole_bytes = b.binary_at(Class::Word, Binary::Sub, bytes, tail);
    let whole_bytes = match words {
        Words::Anywhere { .. } => whole_bytes,
        Words::Aligned { .. } => {
            let aligned = are_aligned(b, [source, dest], word);
            b.if_(
                aligned,
                &[Class::Word],
                |b| b.yield_(&[whole_bytes]),
                |b| b.yield_(&[zero]),
            )[0]
        }
    };
    let run = |b: &mut Builder<'_>, from: ValueId, to: ValueId, width: Width, step: u64| {
        b.loop_(&[from], &[], |b, state| {
            let at = state[0];
            let done = b.compare(Relation::Equal, at, to);
            b.exit_if(done, |b| b.break_(&[]));
            let read = offset(b, source, at);
            let value = b.load(width, read, Offset::Words(0));
            let write = offset(b, dest, at);
            b.store(width, write, Offset::Words(0), value);
            let step = b.constant(Class::Word, step);
            let next = b.binary(Binary::Add, at, step);
            b.continue_(&[next]);
        });
    };
    run(b, zero, whole_bytes, Width::Word, word);
    run(b, whole_bytes, bytes, Width::Byte, 1);
}

fn fill(b: &mut Builder<'_>, dest: ValueId, bytes: ValueId, byte: ValueId) {
    let zero = b.constant(Class::Word, 0);
    b.loop_(&[zero], &[], |b, state| {
        let at = state[0];
        let done = b.compare(Relation::Equal, at, bytes);
        b.exit_if(done, |b| b.break_(&[]));
        let write = offset(b, dest, at);
        b.store(Width::Byte, write, Offset::Words(0), byte);
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    });
}

fn equal(b: &mut Builder<'_>, runs: [ValueId; 2], bytes: ValueId, words: Words) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let Words::Anywhere { word_bits: 32 | 64 } = words else {
        return equal_run(b, runs, [zero, bytes], Width::Byte, 1);
    };
    let step = words.bytes();
    let word = b.constant(Class::Word, step);
    let short = b.compare(Relation::Less, bytes, word);
    b.if_(
        short,
        &[Class::Word],
        |b| {
            let result = equal_run(b, runs, [zero, bytes], Width::Byte, 1);
            b.yield_(&[result]);
        },
        |b| {
            // The final word can overlap the one before. Both loads stay within
            // the runs.
            let last = b.binary_at(Class::Word, Binary::Sub, bytes, word);
            let one = b.constant(Class::Word, 1);
            let before_end = b.binary_at(Class::Word, Binary::Sub, bytes, one);
            let end = whole_words(b, before_end, step);
            let same = equal_run(b, runs, [zero, end], Width::Word, step);
            let result = b.both(same, |b| equal_at(b, runs, last, Width::Word));
            b.yield_(&[result]);
        },
    )[0]
}

// The first and last loads can overlap, but neither goes past the end.
fn short_equality(
    b: &mut Builder<'_>,
    [left, right, count]: [ValueId; 3],
    words: Words,
) -> Option<ValueId> {
    let Words::Anywhere { word_bits: 32 | 64 } = words else {
        return None;
    };
    let bytes = b.constant_value(count)?;
    let (width, size) = piece(bytes, words.bytes())?;
    let runs = [left, right];
    let zero = b.constant(Class::Word, 0);
    let first = equal_at(b, runs, zero, width);
    if bytes == size {
        return Some(first);
    }
    let end = b.constant(Class::Word, bytes - size);
    let last = equal_at(b, runs, end, width);
    Some(b.binary(Binary::And, first, last))
}

fn equal_at(b: &mut Builder<'_>, runs: [ValueId; 2], at: ValueId, width: Width) -> ValueId {
    let [left, right] = runs.map(|base| {
        let address = offset(b, base, at);
        b.load(width, address, Offset::Words(0))
    });
    b.compare(Relation::Equal, left, right)
}

fn equal_run(
    b: &mut Builder<'_>,
    runs: [ValueId; 2],
    [start, end]: [ValueId; 2],
    width: Width,
    step: u64,
) -> ValueId {
    b.loop_(&[start], &[Class::Word], |b, state| {
        let at = state[0];
        let done = b.compare(Relation::Equal, at, end);
        b.exit_if(done, |b| {
            let yes = b.constant(Class::Word, 1);
            b.break_(&[yes]);
        });
        let same = equal_at(b, runs, at, width);
        b.exit_unless(same, |b| {
            let no = b.constant(Class::Word, 0);
            b.break_(&[no]);
        });
        let step = b.constant(Class::Word, step);
        let next = b.binary(Binary::Add, at, step);
        b.continue_(&[next]);
    })[0]
}

fn whole_words(b: &mut Builder<'_>, bytes: ValueId, step: u64) -> ValueId {
    let mask = b.constant(
        Class::Word,
        (u64::MAX >> (64 - b.word().bits())) & !(step - 1),
    );
    b.binary_at(Class::Word, Binary::And, bytes, mask)
}

#[derive(Clone, Copy)]
enum Scan {
    Difference(ValueId, ValueId),
    Find(ValueId, ValueId, Match),
    /// The address of the byte beside the one at the current index.
    Pair([(ValueId, ValueId); 2]),
}

/// A pair ends after the first byte of the run. The search therefore starts at
/// the second byte, and tests each byte together with the one before it.
fn find_pair(
    b: &mut Builder<'_>,
    start: ValueId,
    bytes: ValueId,
    keys: ValueId,
    words: Words,
    counts: barb::Counts,
) -> ValueId {
    let two = b.constant(Class::Word, 2);
    let short = b.compare(Relation::Less, bytes, two);
    b.if_(
        short,
        &[Class::Word],
        |b| b.yield_(&[bytes]),
        |b| {
            let one = b.constant(Class::Word, 1);
            let next = offset(b, start, one);
            let ends = b.binary_at(Class::Word, Binary::Sub, bytes, one);
            let first = b.convert(Class::fixed(8), keys);
            let second = b.shift(Class::Word, Direction::Down, keys, 8);
            let second = b.convert(Class::fixed(8), second);
            let pair = Scan::Pair([(start, first), (next, second)]);
            let found = search(b, pair, ends, words, counts);
            let none = b.compare(Relation::Equal, found, ends);
            let none = b.convert(Class::fixed(1), none);
            let index = b.select_at(Class::Word, none, bytes, found);
            b.yield_(&[index]);
        },
    )[0]
}

/// Writes a search for the first index where the scan stops, or `bytes` if
/// there is none.
///
/// If the target can load words of 32 bits or more from any address, it first
/// skips the whole words that can't contain a stop. Then it goes byte by byte.
fn scan(b: &mut Builder<'_>, scan: Scan, bytes: ValueId, words: Words) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let from = match words {
        Words::Anywhere { word_bits } if word_bits >= 32 => scan_words(b, scan, bytes, word_bits),
        Words::Anywhere { .. } | Words::Aligned { .. } => zero,
    };
    b.loop_(&[from], &[Class::Word], |b, state| {
        let at = state[0];
        let done = b.compare(Relation::Equal, at, bytes);
        b.exit_if(done, |b| b.break_(&[at]));
        let found = |b: &mut Builder<'_>| b.break_(&[at]);
        match scan {
            Scan::Difference(left, right) => {
                let same = equal_at(b, [left, right], at, Width::Byte);
                b.exit_unless(same, found);
            }
            Scan::Find(start, key, kind) => {
                let byte = byte_at(b, start, at);
                let stop = match kind {
                    Match::Equal => b.compare(Relation::Equal, byte, key),
                    Match::Above => b.compare(Relation::Less, key, byte),
                    Match::Among(set) => is_among(b, byte, set),
                    Match::Pair => unreachable!("a pair has a scan of its own"),
                };
                b.exit_if(stop, found);
            }
            Scan::Pair(runs) => {
                let [first, second] = runs.map(|(start, key)| {
                    let byte = byte_at(b, start, at);
                    b.compare(Relation::Equal, byte, key)
                });
                let both = b.binary(Binary::And, first, second);
                b.exit_if(both, found);
            }
        }
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    })[0]
}

fn search(
    b: &mut Builder<'_>,
    search: Scan,
    bytes: ValueId,
    words: Words,
    counts: barb::Counts,
) -> ValueId {
    match words {
        Words::Anywhere {
            word_bits: bits @ (32 | 64),
        } if counts.has(barb::Count::TrailingZeros) => search_words(b, search, bytes, bits),
        _ => scan(b, search, bytes, words),
    }
}

// In a little-endian word, the trailing zeros of the mask give the first byte
// that matches or differs. The final load overlaps only bytes that have already
// been checked.
fn search_words(b: &mut Builder<'_>, search: Scan, bytes: ValueId, bits: u16) -> ValueId {
    let step = b.constant(Class::Word, u64::from(bits / 8));
    let short = b.compare(Relation::Less, bytes, step);
    b.if_(
        short,
        &[Class::Word],
        |b| {
            let found = scan(b, search, bytes, Words::Aligned { word_bits: bits });
            b.yield_(&[found]);
        },
        |b| {
            let ones = (u64::MAX / 255) >> (64 - bits);
            let pattern = Pattern {
                words: repeated(b, search, ones),
                ones,
            };
            let last = b.binary_at(Class::Word, Binary::Sub, bytes, step);
            let zero = b.constant(Class::Word, 0);
            let found = b.loop_(&[zero], &[Class::Word], |b, state| {
                let at = state[0];
                let mask = stop_mask(b, search, at, pattern);
                let missed = b.compare(Relation::Equal, mask, zero);
                b.exit_unless(missed, |b| {
                    let offset = first_byte(b, mask, bits);
                    let found = b.binary(Binary::Add, at, offset);
                    b.break_(&[found]);
                });
                let done = b.compare(Relation::Equal, at, last);
                b.exit_if(done, |b| b.break_(&[bytes]));
                let next = b.binary(Binary::Add, at, step);
                let past = b.compare(Relation::Less, last, next);
                let past = b.convert(Class::fixed(1), past);
                let next = b.select_at(Class::Word, past, last, next);
                b.continue_(&[next]);
            })[0];
            b.yield_(&[found]);
        },
    )[0]
}

fn first_byte(b: &mut Builder<'_>, mask: ValueId, bits: u16) -> ValueId {
    let mask = b.convert(Class::fixed(bits), mask);
    let bit = b.count(
        barb::BitCount {
            count: barb::Count::TrailingZeros,
            bits,
        },
        mask,
    );
    b.shift(Class::Word, Direction::Down, bit, 3)
}

/// Writes a search for the first whole word where the scan might stop. If there
/// is none, it returns the index of the remaining bytes, fewer than a word.
fn scan_words(b: &mut Builder<'_>, scan: Scan, bytes: ValueId, word_bits: u16) -> ValueId {
    let word = u64::from(word_bits / 8);
    let ones = (u64::MAX / 0xff) >> (64 - u32::from(word_bits));
    let pattern = repeated(b, scan, ones);
    let zero = b.constant(Class::Word, 0);
    b.loop_(&[zero], &[Class::Word], |b, state| {
        let at = state[0];
        let rest = b.binary_at(Class::Word, Binary::Sub, bytes, at);
        let whole = b.constant(Class::Word, word);
        let short = b.compare(Relation::Less, rest, whole);
        b.exit_if(short, |b| b.break_(&[at]));
        let mask = stop_mask(
            b,
            scan,
            at,
            Pattern {
                words: pattern,
                ones,
            },
        );
        let missed = b.compare(Relation::Equal, mask, zero);
        b.exit_unless(missed, |b| b.break_(&[at]));
        let whole = b.constant(Class::Word, word);
        let next = b.binary(Binary::Add, at, whole);
        b.continue_(&[next]);
    })[0]
}

#[derive(Clone, Copy)]
struct Pattern {
    /// For each byte operand, a word with that byte repeated. A search for a
    /// set, or for a difference, has none.
    words: [Option<ValueId>; 2],
    /// A word with every byte equal to one.
    ones: u64,
}

fn repeated(b: &mut Builder<'_>, scan: Scan, ones: u64) -> [Option<ValueId>; 2] {
    let bytes = match scan {
        Scan::Find(_, byte, Match::Equal) => [Some(byte), None],
        Scan::Pair([(_, first), (_, second)]) => [Some(first), Some(second)],
        // The low seven bits of a byte plus `127 - bound` carry into its high
        // bit exactly when they are greater than `bound`.
        Scan::Find(_, bound, Match::Above) => {
            let bound = b.convert(Class::Word, bound);
            let most = b.constant(Class::Word, 0x7f);
            [Some(b.binary(Binary::Sub, most, bound)), None]
        }
        Scan::Find(..) | Scan::Difference(..) => [None; 2],
    };
    bytes.map(|byte| {
        let byte = b.convert(Class::Word, byte?);
        let ones = b.constant(Class::Word, ones);
        Some(b.binary(Binary::Mul, byte, ones))
    })
}

fn stop_mask(b: &mut Builder<'_>, scan: Scan, at: ValueId, pattern: Pattern) -> ValueId {
    match (scan, pattern.words) {
        (Scan::Difference(left, right), _) => {
            let left = word_at(b, left, at);
            let right = word_at(b, right, at);
            b.binary(Binary::Xor, left, right)
        }
        (Scan::Find(start, _, Match::Among(set)), _) => {
            let x = word_at(b, start, at);
            let mask = bytes_among(b, x, set, pattern.ones);
            let highs = b.constant(Class::Word, pattern.ones * 128);
            b.binary(Binary::And, mask, highs)
        }
        (Scan::Find(start, _, kind), [Some(key), _]) => {
            let x = word_at(b, start, at);
            let mask = matching_bytes(b, x, kind, key, pattern.ones);
            let highs = b.constant(Class::Word, pattern.ones * 128);
            b.binary(Binary::And, mask, highs)
        }
        (Scan::Pair([(start, _), (next, _)]), [Some(first), Some(second)]) => {
            let [first, second] = [(start, first), (next, second)].map(|(start, key)| {
                let x = word_at(b, start, at);
                b.binary(Binary::Xor, x, key)
            });
            let x = b.binary(Binary::Or, first, second);
            let zero = b.constant(Class::Word, 0);
            let mask = matching_bytes(b, x, Match::Equal, zero, pattern.ones);
            let highs = b.constant(Class::Word, pattern.ones * 128);
            b.binary(Binary::And, mask, highs)
        }
        (Scan::Find(..) | Scan::Pair(..), _) => unreachable!("a search has a pattern"),
    }
}

fn is_among(b: &mut Builder<'_>, byte: ValueId, set: barb::ByteSet) -> ValueId {
    either(b, set.runs(), |b, run| {
        let [low, high] =
            [run.low, run.high].map(|bound| b.constant(Class::fixed(8), u64::from(bound)));
        if run.low == run.high {
            return b.compare(Relation::Equal, byte, low);
        }
        let outside = match (run.low, run.high) {
            (0, _) => b.compare(Relation::Less, high, byte),
            (_, u8::MAX) => b.compare(Relation::Less, byte, low),
            _ => {
                let below = b.compare(Relation::Less, byte, low);
                let above = b.compare(Relation::Less, high, byte);
                b.binary(Binary::Or, below, above)
            }
        };
        let zero = b.constant(Class::Word, 0);
        b.compare(Relation::Equal, outside, zero)
    })
}

/// Returns a word with the high bit of a byte set if that byte of `x` is in
/// `set`. The other bits can be anything.
fn bytes_among(b: &mut Builder<'_>, x: ValueId, set: barb::ByteSet, ones: u64) -> ValueId {
    either(b, set.runs(), |b, run| {
        // The high bit is set if a byte of `x` is at least `from`, or not
        // ASCII.
        let reaches = |b: &mut Builder<'_>, from: u8| {
            let added = b.constant(Class::Word, ones * u64::from(128 - from));
            raised(b, x, added, ones)
        };
        if run.low == run.high {
            let key = b.constant(Class::Word, ones * u64::from(run.low));
            return matching_bytes(b, x, Match::Equal, key, ones);
        }
        match (run.low, run.high) {
            (low, u8::MAX) => reaches(b, low),
            (0, high) => {
                let past = reaches(b, high + 1);
                let highs = b.constant(Class::Word, ones * 128);
                b.binary(Binary::Xor, past, highs)
            }
            (low, high) => {
                let past = reaches(b, high + 1);
                let from = reaches(b, low);
                b.binary(Binary::Xor, from, past)
            }
        }
    })
}

fn either(
    b: &mut Builder<'_>,
    runs: &[barb::ByteRun],
    mut test: impl FnMut(&mut Builder<'_>, barb::ByteRun) -> ValueId,
) -> ValueId {
    let (&first, rest) = runs.split_first().expect("a set has a run");
    let first = test(b, first);
    rest.iter().fold(first, |so_far, &run| {
        let this = test(b, run);
        b.binary(Binary::Or, so_far, this)
    })
}

/// Returns a word with the high bit of a byte set if that byte of `x` matches.
/// The other bits can be anything.
// A zero byte has its high bit clear in `(x & lows) + lows | x`.
fn matching_bytes(
    b: &mut Builder<'_>,
    x: ValueId,
    kind: Match,
    pat: ValueId,
    ones: u64,
) -> ValueId {
    match kind {
        Match::Equal => {
            let x = b.binary(Binary::Xor, x, pat);
            let lows = b.constant(Class::Word, ones * 127);
            let marked = raised(b, x, lows, ones);
            let highs = b.constant(Class::Word, ones * 128);
            b.binary(Binary::Xor, marked, highs)
        }
        Match::Above => raised(b, x, pat, ones),
        Match::Among(_) | Match::Pair => unreachable!("tested a run or a byte at a time"),
    }
}

/// Computes `(x & 0x7f7f…) + added | x`. No byte of `added` may be above 0x7f,
/// so that no byte carries into the next.
fn raised(b: &mut Builder<'_>, x: ValueId, added: ValueId, ones: u64) -> ValueId {
    let lows = b.constant(Class::Word, ones * 0x7f);
    let low = b.binary(Binary::And, x, lows);
    let sum = b.binary(Binary::Add, low, added);
    b.binary(Binary::Or, sum, x)
}

fn word_at(b: &mut Builder<'_>, start: ValueId, at: ValueId) -> ValueId {
    let address = offset(b, start, at);
    b.load(Width::Word, address, Offset::Words(0))
}

fn byte_at(b: &mut Builder<'_>, start: ValueId, at: ValueId) -> ValueId {
    let address = offset(b, start, at);
    b.load_as(Width::Byte, address, Offset::Words(0), Class::fixed(8))
}

fn offset(b: &mut Builder<'_>, start: ValueId, at: ValueId) -> ValueId {
    let start = b.convert(Class::Word, start);
    let address = b.binary(Binary::Add, start, at);
    b.convert(Class::Address, address)
}

fn are_aligned(b: &mut Builder<'_>, addresses: [ValueId; 2], word: u64) -> ValueId {
    let [first, second] = addresses.map(|address| b.convert(Class::Word, address));
    let either = b.binary(Binary::Or, first, second);
    let mask = b.constant(Class::Word, word - 1);
    let past = b.binary(Binary::And, either, mask);
    let zero = b.constant(Class::Word, 0);
    b.compare(Relation::Equal, past, zero)
}
