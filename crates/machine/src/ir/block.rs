//! Block memory: a copy, fill, comparison or search of a run of bytes as
//! one operation, [`super::Op::Block`].
//!
//! Targets with string, bulk or wide instructions select it, and for any
//! other [`expand_blocks`] writes it out as the loops the shared runtime
//! always wrote. Passes read a copy or a fill as a store to its whole run
//! and the others as loads of theirs. The operation moves bytes only:
//! copying elements that hold claims is a copy and then a walk taking
//! claims, as `seq.copy` is.

use super::program::Convertible;
use super::{Binary, Builder, Class, FunctionId, Offset, Op, Program, Relation, ValueId, Width};

/// What a target does with block operations itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Native {
    /// Every one is written out.
    Nothing,
    /// Copies and fills are selected, and comparisons and searches written
    /// out.
    Moves(Placement),
}

/// Where a copy or a fill whose count is not known to be short is placed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    /// Where it is needed: its selection is a few instructions.
    Inline,
    /// Once, in a routine every use calls: its selection is long enough
    /// that a copy at every use would grow an image by a tenth.
    Shared,
}

/// The longest copy or fill of a known count written as loads and stores.
#[must_use]
pub fn is_short(bytes: u64, word_bits: u16) -> bool {
    bytes <= 2 * u64::from(word_bits / 8)
}

/// `program` with each block operation the target does not select written
/// out as loops, a word at a time where `words` allows.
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
    let select = |p: &Program, op| {
        let Op::Block { block, operands } = op else {
            return None;
        };
        let &[first, second, third] = p.values(operands) else {
            panic!("three block operands")
        };
        let args = [first, second, third];
        let short = if matches!(native, Native::Moves(_)) && block.writes() {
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
    };
    Builder::expand(program, select, |b, (block, args, bytes)| {
        if let Some(bytes) = bytes {
            short(b, block, args, words, bytes);
            None
        } else if let Some(found) = find_words(b, args, block.kind, words, counts) {
            Some(found)
        } else if block.kind == BlockKind::Equal
            && let Some(same) = short_equality(b, args, words)
        {
            Some(same)
        } else if let Some(shared) = &mut shared
            && matches!(block.kind, BlockKind::Equal | BlockKind::Difference)
        {
            Some(shared.compare(b, &args, block.kind))
        } else {
            write_out(b, block, &args, words)
        }
    });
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

    fn compare(&mut self, b: &mut Builder, operands: &[ValueId], kind: BlockKind) -> ValueId {
        let difference = *self.difference.get_or_insert_with(|| {
            let words = self.words;
            b.define_routine(
                "block.difference",
                &[Class::Address, Class::Address, Class::Word],
                &[Class::Word],
                |b, args| {
                    let index = shared_difference(b, [args[0], args[1]], args[2], words);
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

/// What the operation does, and what is known of its runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub kind: BlockKind,
    /// Both addresses and the count of bytes are multiples of this width.
    pub unit: Width,
}

/// The operands of each kind are in the order they are listed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BlockKind {
    /// `(source, destination, bytes)`.
    Copy(Overlap),
    /// `(destination, bytes, byte)`.
    Fill,
    /// `(left, right, bytes)`, returning the index of the first byte that
    /// differs, or `bytes` where none does.
    Difference,
    /// `(left, right, bytes)`, returning one if the bytes are equal.
    Equal,
    /// `(start, bytes, byte)`, returning the index of the first byte that
    /// matches `byte`, or `bytes` where none does.
    Find(Match),
}

/// How a searched byte matches the operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Match {
    Equal,
    /// Above an operand below 128, as a byte past ASCII is above 127.
    Above,
}

/// How a copy's source and destination may lie.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Overlap {
    Disjoint,
    /// Disjoint runs at most 16 bytes long.
    DisjointShort,
    /// The destination is at or below the source, and the bytes are copied
    /// from the lowest up, as moving a run towards its buffer's front needs.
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

    /// The class each operand must fit.
    #[must_use]
    pub const fn operand_classes(self) -> [Class; 3] {
        const BYTE: Class = Class::fixed(8);
        match self.kind {
            BlockKind::Copy(_) | BlockKind::Difference | BlockKind::Equal => {
                [Class::Address, Class::Address, Class::Word]
            }
            BlockKind::Fill | BlockKind::Find(_) => [Class::Address, Class::Word, BYTE],
        }
    }

    #[must_use]
    pub const fn result(self) -> Option<Class> {
        match self.kind {
            BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) => Some(Class::Word),
            BlockKind::Copy(_) | BlockKind::Fill => None,
        }
    }

    #[must_use]
    pub const fn writes(self) -> bool {
        matches!(self.kind, BlockKind::Copy(_) | BlockKind::Fill)
    }

    /// The operand holding the count of bytes.
    #[must_use]
    pub const fn count_operand(self) -> usize {
        match self.kind {
            BlockKind::Copy(_) | BlockKind::Difference | BlockKind::Equal => 2,
            BlockKind::Fill | BlockKind::Find(_) => 1,
        }
    }
}

/// `block` over `operands` as a loop of loads and stores a word at a time
/// where `words` allows and a byte at a time after, returning the index
/// where it returns one.
///
/// # Panics
/// If `operands` are not the three `block` takes.
pub fn write_out(
    b: &mut Builder<'_>,
    block: Block,
    operands: &[ValueId],
    words: Words,
) -> Option<ValueId> {
    let &[first, second, third] = operands else {
        panic!("a block operation takes three operands");
    };
    match block.kind {
        BlockKind::Copy(_) => {
            copy(b, [first, second], third, words);
            None
        }
        BlockKind::Fill => {
            fill(b, first, second, third);
            None
        }
        BlockKind::Difference => Some(scan(b, Scan::Difference(first, second), third, words)),
        BlockKind::Equal => Some(equal(b, [first, second], third, words)),
        BlockKind::Find(matching) => {
            Some(scan(b, Scan::Find(first, third, matching), second, words))
        }
    }
}

/// A copy or a fill of a known count of at most two words, written as the
/// loads and then the stores of at most two pieces, which may overlap:
/// fewer instructions than a target's loop or string instruction starts
/// with.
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
        BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) => {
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

/// The widest width no wider than a word whose bytes, twice over, cover
/// `bytes`, and its count of bytes; none for an empty run.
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

/// Whether a target copies a word at a time, and the width of its word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Words {
    /// The target loads a word from any address.
    Anywhere { word_bits: u16 },
    /// The target loads only aligned words, so a copy tests its addresses.
    Aligned { word_bits: u16 },
}

impl Words {
    fn bytes(self) -> u64 {
        match self {
            Self::Anywhere { word_bits } | Self::Aligned { word_bits } => u64::from(word_bits / 8),
        }
    }
}

/// A word loop and then a byte loop, as `seq.move` has always run: the
/// bytes are read and written from the lowest up, which a copy downward
/// within one run needs.
fn copy(b: &mut Builder<'_>, [source, dest]: [ValueId; 2], bytes: ValueId, words: Words) {
    let word = words.bytes();
    let zero = b.constant(Class::Word, 0);
    let whole = b.constant(Class::Word, word);
    let tail = b.binary(Binary::Mod, bytes, whole);
    let whole_bytes = b.binary(Binary::Sub, bytes, tail);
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
            // The final word can overlap its predecessor. Both loads
            // stay in bounds and read only bytes of the given runs.
            let last = b.binary(Binary::Sub, bytes, word);
            let one = b.constant(Class::Word, 1);
            let before_end = b.binary(Binary::Sub, bytes, one);
            let end = whole_words(b, before_end, step);
            let same = equal_run(b, runs, [zero, end], Width::Word, step);
            let result = b.both(same, |b| equal_at(b, runs, last, Width::Word));
            b.yield_(&[result]);
        },
    )[0]
}

// The first and last loads may overlap but neither crosses the end.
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

fn shared_difference(
    b: &mut Builder<'_>,
    runs: [ValueId; 2],
    bytes: ValueId,
    words: Words,
) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let step = words.bytes();
    let whole = whole_words(b, bytes, step);
    let first = difference_run(b, runs, [zero, whole], Width::Word, step);
    difference_run(b, runs, [first, bytes], Width::Byte, 1)
}

fn whole_words(b: &mut Builder<'_>, bytes: ValueId, step: u64) -> ValueId {
    let mask = b.constant(
        Class::Word,
        (u64::MAX >> (64 - b.word().bits())) & !(step - 1),
    );
    b.binary(Binary::And, bytes, mask)
}

fn difference_run(
    b: &mut Builder<'_>,
    runs: [ValueId; 2],
    [start, end]: [ValueId; 2],
    width: Width,
    step: u64,
) -> ValueId {
    b.loop_(&[start], &[Class::Word], |b, state| {
        let at = state[0];
        let done = b.compare(Relation::Equal, at, end);
        b.exit_if(done, |b| b.break_(&[at]));
        let [left, right] = runs.map(|base| {
            let address = offset(b, base, at);
            b.load(width, address, Offset::Words(0))
        });
        let same = b.compare(Relation::Equal, left, right);
        b.exit_unless(same, |b| b.break_(&[at]));
        let step = b.constant(Class::Word, step);
        let next = b.binary(Binary::Add, at, step);
        b.continue_(&[next]);
    })[0]
}

#[derive(Clone, Copy)]
enum Scan {
    Difference(ValueId, ValueId),
    Find(ValueId, ValueId, Match),
}

/// The first index below `bytes` where the scan stops, or `bytes`: whole
/// words passed over first where the target reads them anywhere, then
/// bytes from the word where one might stop.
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
        let (left, right) = match scan {
            Scan::Difference(left, right) => {
                let left = byte_at(b, left, at);
                (left, byte_at(b, right, at))
            }
            Scan::Find(start, byte, _) => (byte_at(b, start, at), byte),
        };
        let stop = match scan {
            Scan::Difference(..) => {
                let same = b.compare(Relation::Equal, left, right);
                let zero = b.constant(Class::Word, 0);
                b.compare(Relation::Equal, same, zero)
            }
            Scan::Find(.., Match::Equal) => b.compare(Relation::Equal, left, right),
            Scan::Find(.., Match::Above) => b.compare(Relation::Less, right, left),
        };
        b.exit_if(stop, |b| b.break_(&[at]));
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    })[0]
}

// Every matching byte sets its high bit. In a little-endian word the
// trailing zeros locate the first one. Overlap the last load only with
// bytes already known to have missed.
fn find_words(
    b: &mut Builder<'_>,
    [start, bytes, key]: [ValueId; 3],
    block: BlockKind,
    words: Words,
    counts: barb::Counts,
) -> Option<ValueId> {
    let BlockKind::Find(kind) = block else {
        return None;
    };
    let Words::Anywhere {
        word_bits: bits @ (32 | 64),
    } = words
    else {
        return None;
    };
    if !counts.has(barb::Count::TrailingZeros) {
        return None;
    }
    Some(find_run(b, start, bytes, key, kind, bits))
}
fn find_run(
    b: &mut Builder<'_>,
    start: ValueId,
    bytes: ValueId,
    key: ValueId,
    kind: Match,
    bits: u16,
) -> ValueId {
    let step = b.constant(Class::Word, u64::from(bits / 8));
    let short = b.compare(Relation::Less, bytes, step);
    let search = Scan::Find(start, key, kind);
    b.if_(
        short,
        &[Class::Word],
        |b| {
            let found = scan(b, search, bytes, Words::Aligned { word_bits: bits });
            b.yield_(&[found]);
        },
        |b| {
            let ones = (u64::MAX / 255) >> (64 - bits);
            let pattern = repeated(b, search, ones).unwrap();
            let last = b.binary_at(Class::Word, Binary::Sub, bytes, step);
            let zero = b.constant(Class::Word, 0);
            let found = b.loop_(&[zero], &[Class::Word], |b, state| {
                let at = state[0];
                let x = word_at(b, start, at);
                let mask = matching_bytes(b, x, kind, pattern, ones);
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
    b.shift(Class::Word, super::Direction::Down, bit, 3)
}

/// The index of the first whole word where the scan might stop, or of the
/// last bytes, fewer than a word.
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
        let stops = stops_in_word(
            b,
            scan,
            at,
            Pattern {
                word: pattern,
                ones,
            },
        );
        b.exit_if(stops, |b| b.break_(&[at]));
        let whole = b.constant(Class::Word, word);
        let next = b.binary(Binary::Add, at, whole);
        b.continue_(&[next]);
    })[0]
}

#[derive(Clone, Copy)]
struct Pattern {
    /// The search's operand in every byte of a word, where there is one.
    word: Option<ValueId>,
    /// A one in every byte of a word.
    ones: u64,
}

fn repeated(b: &mut Builder<'_>, scan: Scan, ones: u64) -> Option<ValueId> {
    let byte = match scan {
        Scan::Find(_, byte, Match::Equal) => b.convert(Class::Word, byte),
        // Each byte's low seven bits plus `127 - bound` carry into its high
        // bit exactly where the byte is above the bound.
        Scan::Find(_, bound, Match::Above) => {
            let bound = b.convert(Class::Word, bound);
            let most = b.constant(Class::Word, 0x7f);
            b.binary(Binary::Sub, most, bound)
        }
        Scan::Difference(..) => return None,
    };
    let ones = b.constant(Class::Word, ones);
    Some(b.binary(Binary::Mul, byte, ones))
}

/// Whether the word at `at` holds a byte where the scan stops.
fn stops_in_word(b: &mut Builder<'_>, scan: Scan, at: ValueId, pattern: Pattern) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let none = match (scan, pattern.word) {
        (Scan::Difference(left, right), _) => {
            let left = word_at(b, left, at);
            let right = word_at(b, right, at);
            b.compare(Relation::Equal, left, right)
        }
        (Scan::Find(start, _, kind), Some(key)) => {
            let x = word_at(b, start, at);
            let mask = matching_bytes(b, x, kind, key, pattern.ones);
            b.compare(Relation::Equal, mask, zero)
        }
        (Scan::Find(..), None) => unreachable!("a search has a pattern"),
    };
    b.compare(Relation::Equal, none, zero)
}

// A zero byte has its high bit clear in (x & lows) + lows | x.
fn matching_bytes(
    b: &mut Builder<'_>,
    x: ValueId,
    kind: Match,
    pat: ValueId,
    ones: u64,
) -> ValueId {
    let highs = b.constant(Class::Word, ones * 128);
    let mask = match kind {
        Match::Equal => {
            let x = b.binary(Binary::Xor, x, pat);
            let lows = b.constant(Class::Word, ones * 127);
            let marked = raised(b, x, lows, ones);
            b.binary(Binary::Xor, marked, highs)
        }
        Match::Above => raised(b, x, pat, ones),
    };
    b.binary(Binary::And, mask, highs)
}

/// `(x & 0x7f7f…) + added | x`, where no byte of `added` is above 0x7f, so
/// no byte carries into the next.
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
