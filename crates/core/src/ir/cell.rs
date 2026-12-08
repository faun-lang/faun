//! Runtime support for immutable algebraic cells.
//!
//! A cell shares the natural runtime's heap and its block's first two
//! words: total bytes, then reference count. [`Header`] says where its
//! constructor tag and its variant lie: in the low bits of its address,
//! which every block leaves clear, beside the size in word 0, or in words
//! of their own after the count. The fields follow, laid out as
//! [`super::packing`] says. Each [`Family`] of cells whose fields hold a
//! claim has a release routine that knows where those fields lie, shared
//! by families that are given up alike; one whose fields hold none is
//! given up by freeing its block.

mod codes;
mod family;
#[cfg(test)]
mod family_tests;
mod release;
mod runs;
pub(super) use codes::Codes;
pub(super) use family::{Built, Families, Family};
pub(super) use release::Releases;
pub(super) use runs::Runs;

use super::natural::{
    CellBlocks, Counted, Counting, Helper, Library as NaturalLibrary, SizeWord, block_bytes,
    most_block_bytes,
};
use super::packing::{BUFFER, CELL, HeldKinds, NATURAL, Packed};
use super::{
    Binary, Builder, Class, Direction, FunctionId, Offset, Program, Relation, ValueId, Width,
};

/// Where a cell keeps its tag and its variant. One layout serves a whole
/// program, since a tag is read before the shape is known.
#[derive(Clone, Copy, Debug)]
pub(super) struct Header {
    word_bits: u16,
    layout: Layout,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Layout {
    /// Both are the low bits of a cell's address, the tag lowest and
    /// exclusive-ored with `flip`, and word 0 is the block's size alone. A
    /// block starts on a word, so a word of 8 bytes leaves three bits, of 4
    /// two and of 2 one. The tag most cells with fields are built with is
    /// flipped to zero, so that most addresses are their blocks'.
    Address { tag_bits: u16, flip: u64 },
    /// Both share word 0 with the block's size: the size in the lowest
    /// `size_bits` with bit 0 set, the tag in the next `tag_bits`, the
    /// variant in the rest. The fields follow the count.
    Shared { size_bits: u16, tag_bits: u16 },
    /// Each follows the count, `part` wide.
    Apart { part: Width },
}

/// What a program's cells ask of their header.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Needs {
    /// The most bytes the fields of a cell with a count take.
    pub fields: u64,
    pub greatest_tag: u64,
    pub greatest_variant: u64,
    /// Whether a cell with a count holds a cell: such a type builds cells
    /// without bound, each small, so a word less of each is worth the
    /// allocator telling its blocks apart.
    pub nested: bool,
    /// A node in a region has no count, and lies where its fields are as
    /// far from its tag as a counted cell's.
    pub region_nodes: bool,
    /// The tag to give a code of zero, where the address holds the tag.
    pub flip: u32,
}

impl Header {
    /// The narrowest header that holds what `needs` says, on any program:
    /// the layouts that share word 0, widest size first given up, then
    /// tag and variant apart.
    pub(super) fn of(word_bits: u16, needs: Needs) -> Self {
        let tag_bits = bits(needs.greatest_tag);
        if tag_bits + bits(needs.greatest_variant) <= address_bits(word_bits) {
            let flip = u64::from(needs.flip);
            assert!(flip >> tag_bits == 0, "the tag flipped is one of the tags");
            return Self {
                word_bits,
                layout: Layout::Address { tag_bits, flip },
            };
        }
        let word = u64::from(word_bits / 8);
        let block = most_block_bytes(Self::capacity_past(2 * word, needs.fields, word), word);
        let shared = Self::shared_layouts(word_bits, needs.greatest_tag)
            .into_iter()
            .find(|&(size_bits, tag_bits)| {
                needs.nested
                    && !needs.region_nodes
                    && block >> size_bits == 0
                    && needs.greatest_tag >> tag_bits == 0
                    && needs.greatest_variant >> (word_bits - size_bits - tag_bits) == 0
            });
        let layout = match shared {
            Some((size_bits, tag_bits)) => Layout::Shared {
                size_bits,
                tag_bits,
            },
            None => Self::apart(word_bits, needs.greatest_tag.max(needs.greatest_variant)),
        };
        Self { word_bits, layout }
    }

    /// The splits of word 0 into size and tag bits to try, in order. A
    /// field that is whole bytes is read by one narrow load, and a tag and
    /// variant that are half a word together are stored at once in a
    /// block reused, so those come first.
    fn shared_layouts(word_bits: u16, greatest_tag: u64) -> Vec<(u16, u16)> {
        match word_bits {
            64 => vec![(32, 16), (16, 16)],
            32 => vec![(16, 8), (8, 8)],
            _ => {
                let tag_bits = u16::try_from(u64::BITS - greatest_tag.leading_zeros())
                    .expect("at most 64")
                    .clamp(1, 8);
                vec![(8, tag_bits)]
            }
        }
    }

    const fn apart(word_bits: u16, most: u64) -> Layout {
        let half = match word_bits {
            64 => Width::Bits32,
            32 => Width::Bits16,
            _ => Width::Byte,
        };
        let fits = most >> (word_bits / 2) == 0;
        Layout::Apart {
            part: if fits { half } else { Width::Word },
        }
    }

    /// Whether a cell's address holds its tag.
    pub(super) const fn is_in_address(self) -> bool {
        matches!(self.layout, Layout::Address { .. })
    }

    /// Whether word 0 of a cell holds more than its size.
    pub(super) const fn shares_word_0(self) -> bool {
        matches!(self.layout, Layout::Shared { .. })
    }

    pub(super) const fn word_bits(self) -> u16 {
        self.word_bits
    }

    fn word_bytes(self) -> u64 {
        u64::from(self.word_bits / 8)
    }

    fn at(bytes: u64) -> Offset {
        Offset::Bytes(i32::try_from(bytes).expect("a header is a few words"))
    }

    /// Where a cell's fields begin, in bytes from its start.
    pub(super) fn fields(self) -> u64 {
        match self.layout {
            Layout::Address { .. } | Layout::Shared { .. } => 2 * self.word_bytes(),
            Layout::Apart { part } => {
                2 * self.word_bytes() + 2 * u64::from(part.bytes(self.word_bits))
            }
        }
    }

    /// How many bytes to ask the allocator for, for a cell whose fields
    /// take `fields` bytes: what lies past the three words every block
    /// has, and never none, which is answered with the one empty object.
    pub(super) fn capacity(self, fields: u64) -> u64 {
        Self::capacity_past(self.fields(), fields, self.word_bytes())
    }

    fn capacity_past(fields_at: u64, fields: u64, word: u64) -> u64 {
        (fields_at + fields).saturating_sub(3 * word).max(1)
    }

    /// How the allocator reads word 0 of a block in use.
    pub(super) const fn size_word(self) -> SizeWord {
        match self.layout {
            Layout::Shared { size_bits, .. } => SizeWord::Shared {
                size: (1 << size_bits) - 2,
            },
            Layout::Address { .. } | Layout::Apart { .. } => SizeWord::Whole,
        }
    }

    /// The value of a cell of `tag` and `variant` whose block is at
    /// `block`.
    pub(super) fn tagged(
        self,
        b: &mut Builder<'_>,
        block: ValueId,
        tag: u32,
        variant: u64,
    ) -> ValueId {
        let Some(code) = self.code(tag, variant) else {
            return block;
        };
        if code == 0 {
            return block;
        }
        let at = b.convert(W, block);
        let code = number(b, code);
        let tagged = b.binary(Binary::Or, at, code);
        b.convert(A, tagged)
    }

    /// Where the block of the cell `value` lies, and how many bytes past
    /// its start `value` points: none but where the tag is in the
    /// address, and there the cell's code where `code` knows it.
    pub(super) fn block(self, b: &mut Builder<'_>, value: ValueId, code: Option<u64>) -> Located {
        if !matches!(self.layout, Layout::Address { .. }) {
            return Located { at: value, past: 0 };
        }
        if let Some(past) = code {
            return Located { at: value, past };
        }
        let at = b.convert(W, value);
        let word = u64::MAX >> (64 - self.word_bits);
        let mask = number(b, word & !((1 << address_bits(self.word_bits)) - 1));
        let block = b.binary(Binary::And, at, mask);
        Located {
            at: b.convert(A, block),
            past: 0,
        }
    }

    /// The cell `value` as its count is read, its block where the cell's
    /// code is `code`, and passed as itself, or as its block where
    /// `to_block` says the routine for the rare cases takes a block.
    pub(super) fn counted(
        self,
        b: &mut Builder<'_>,
        value: ValueId,
        code: Option<u64>,
        to_block: bool,
    ) -> Counted {
        let located = self.block(b, value, code);
        let passed = if to_block && located.past != 0 {
            let at = b.convert(W, value);
            let past = number(b, located.past);
            let block = b.binary(Binary::Sub, at, past);
            b.convert(A, block)
        } else if to_block {
            located.at
        } else {
            value
        };
        Counted {
            at: located.at,
            count: located.offset(self.word_bytes()),
            passed,
        }
    }

    /// The address `at`, a word, with the code a cell's holds cleared
    /// where `kind`, read while the program runs, is a cell's. A buffer's
    /// address may have any bits set.
    fn untagged_where(self, b: &mut Builder<'_>, at: ValueId, kind: ValueId) -> ValueId {
        if !matches!(self.layout, Layout::Address { .. }) {
            return at;
        }
        let cell = number(b, CELL);
        let is_cell = b.compare(Relation::Equal, kind, cell);
        let zero = number(b, 0);
        let all = b.binary(Binary::Sub, zero, is_cell);
        let low = number(b, (1 << address_bits(self.word_bits)) - 1);
        let code = b.binary(Binary::And, all, low);
        let code = b.binary(Binary::And, at, code);
        b.binary(Binary::Sub, at, code)
    }

    /// The low bits of the cell `value`'s address: its tag and variant
    /// where the address holds them.
    pub(super) fn code_of_value(self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let at = b.convert(W, value);
        let mask = number(b, (1 << address_bits(self.word_bits)) - 1);
        b.binary(Binary::And, at, mask)
    }

    /// The code in the address of a cell of `tag` and `variant`, where
    /// the address holds one.
    pub(super) fn code(self, tag: u32, variant: u64) -> Option<u64> {
        match self.layout {
            Layout::Address { tag_bits, flip } => {
                Some((u64::from(tag) ^ flip) | variant << tag_bits)
            }
            _ => None,
        }
    }

    /// The tag of `object` as its address holds it, with the tag flipped
    /// to zero flipped, and how to compare it with a tag, where the
    /// address holds the tag.
    pub(super) fn code_tag(self, b: &mut Builder<'_>, object: ValueId) -> Option<CodeTag> {
        let Layout::Address { tag_bits, flip } = self.layout else {
            return None;
        };
        let at = b.convert(W, object);
        let mask = number(b, (1 << tag_bits) - 1);
        let code = b.binary(Binary::And, at, mask);
        Some(CodeTag {
            code,
            flip,
            most: (1 << tag_bits) - 1,
        })
    }

    pub(super) fn tag(self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        match self.layout {
            Layout::Address { .. } => {
                let read = self.code_tag(b, object).expect("the address holds the tag");
                read.tag(b)
            }
            Layout::Shared {
                size_bits,
                tag_bits,
            } => Self::bits(b, object, size_bits, tag_bits),
            Layout::Apart { part } => b.load(part, object, Self::at(2 * self.word_bytes())),
        }
    }

    fn variant(self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        match self.layout {
            Layout::Address { tag_bits, .. } => {
                let at = b.convert(W, object);
                let low = if tag_bits == 0 {
                    at
                } else {
                    b.shift(W, Direction::Down, at, tag_bits)
                };
                let mask = number(b, (1 << (address_bits(self.word_bits) - tag_bits)) - 1);
                b.binary(Binary::And, low, mask)
            }
            Layout::Shared {
                size_bits,
                tag_bits,
            } => {
                let from = size_bits + tag_bits;
                Self::bits(b, object, from, self.word_bits - from)
            }
            Layout::Apart { part } => {
                let at = 2 * self.word_bytes() + u64::from(part.bytes(self.word_bits));
                b.load(part, object, Self::at(at))
            }
        }
    }

    /// The `count` bits `from` bits into word 0 of `object`: one narrow
    /// load where they are whole bytes, and otherwise part of one byte.
    fn bits(b: &mut Builder<'_>, object: ValueId, from: u16, count: u16) -> ValueId {
        let at = Self::at(u64::from(from / 8));
        if let Some(width) = Self::width(count) {
            assert!(from.is_multiple_of(8), "a narrow load begins at a byte");
            return b.load(width, object, at);
        }
        let within = from % 8;
        assert!(
            within + count <= 8,
            "a header field is whole bytes or within one"
        );
        let byte = b.load(Width::Byte, object, at);
        let low = if within == 0 {
            byte
        } else {
            b.shift(W, Direction::Down, byte, within)
        };
        let mask = number(b, (1 << count) - 1);
        b.binary(Binary::And, low, mask)
    }

    /// Word 0 of a new cell whose fields take `fields` bytes, where cells
    /// share it.
    pub(super) fn shared(self, fields: u64, tag: u32, variant: u64) -> Option<Shared> {
        let capacity = self.capacity(fields);
        if let Layout::Address { .. } = self.layout {
            return Some(Shared {
                size: block_bytes(capacity, self.word_bytes()),
                capacity,
                rest: 0,
            });
        }
        let Layout::Shared {
            size_bits,
            tag_bits,
        } = self.layout
        else {
            return None;
        };
        let size = block_bytes(capacity, self.word_bytes());
        assert!(
            size >> size_bits == 0,
            "the header was chosen to hold every size"
        );
        Some(Shared {
            size,
            capacity,
            rest: self.shared_word(size_bits, tag_bits, tag, variant),
        })
    }

    /// Store a cell's tag and its variant in a block that holds its size
    /// and mark: one a cell was given up in, where cells share word 0, and
    /// any otherwise.
    pub(super) fn store(self, b: &mut Builder<'_>, object: ValueId, tag: u32, variant: u64) {
        match self.layout {
            Layout::Address { .. } => {}
            Layout::Shared {
                size_bits,
                tag_bits,
            } => self.store_beside_size(b, object, (size_bits, tag_bits), tag, variant),
            Layout::Apart { part } => self.store_apart(b, object, part, tag, variant),
        }
    }

    /// One narrow store where the bits past the size are a width of
    /// their own, and otherwise one each for the tag and the variant,
    /// which every layout chosen then makes whole bytes.
    fn store_beside_size(
        self,
        b: &mut Builder<'_>,
        object: ValueId,
        (size_bits, tag_bits): (u16, u16),
        tag: u32,
        variant: u64,
    ) {
        let variant_bits = self.word_bits - size_bits - tag_bits;
        let tag = u64::from(tag);
        assert!(
            tag >> tag_bits == 0 && variant >> variant_bits == 0,
            "the header was chosen to hold every tag and variant"
        );
        let mut store = |from: u16, bits: u16, value: u64| {
            let width = Self::width(bits).expect("a header field of whole bytes");
            let value = number(b, value);
            b.store(width, object, Self::at(u64::from(from / 8)), value);
        };
        if Self::width(tag_bits + variant_bits).is_some() {
            store(
                size_bits,
                tag_bits + variant_bits,
                tag | variant << tag_bits,
            );
        } else {
            store(size_bits, tag_bits, tag);
            store(size_bits + tag_bits, variant_bits, variant);
        }
    }

    const fn width(bits: u16) -> Option<Width> {
        match bits {
            8 => Some(Width::Byte),
            16 => Some(Width::Bits16),
            32 => Some(Width::Bits32),
            _ => None,
        }
    }

    /// Word 0 of a cell but for its size.
    fn shared_word(self, size_bits: u16, tag_bits: u16, tag: u32, variant: u64) -> u64 {
        let tag = u64::from(tag);
        let variant_bits = self.word_bits - size_bits - tag_bits;
        assert!(
            tag >> tag_bits == 0 && variant >> variant_bits == 0,
            "the header was chosen to hold every tag and variant"
        );
        1 | tag << size_bits | variant << (size_bits + tag_bits)
    }

    fn store_apart(
        self,
        b: &mut Builder<'_>,
        object: ValueId,
        part: Width,
        tag: u32,
        variant: u64,
    ) {
        let tag_at = 2 * self.word_bytes();
        if part == Width::Word {
            let tag = number(b, u64::from(tag));
            b.store(Width::Word, object, Self::at(tag_at), tag);
            let variant = number(b, variant);
            let at = Self::at(tag_at + self.word_bytes());
            b.store(Width::Word, object, at, variant);
        } else {
            let both = number(b, u64::from(tag) | variant << (self.word_bits / 2));
            b.store(Width::Word, object, Self::at(tag_at), both);
        }
    }

    /// The bytes of a cell laid out before the program runs, from its
    /// start to its fields. It is immortal: nothing counts claims to it or
    /// frees it, so no release reads its variant, and no search its size.
    pub(super) fn known(self, tag: u32) -> Vec<u8> {
        let word = usize::from(self.word_bits / 8);
        let immortal = u64::MAX >> (64 - self.word_bits);
        let words = match self.layout {
            Layout::Address { .. } => vec![0, immortal],
            Layout::Shared {
                size_bits,
                tag_bits,
            } => vec![self.shared_word(size_bits, tag_bits, tag, 0), immortal],
            Layout::Apart { .. } => vec![0, immortal, u64::from(tag)],
        };
        let mut bytes: Vec<u8> = words
            .iter()
            .flat_map(|value| value.to_le_bytes()[..word].to_vec())
            .collect();
        bytes.resize(usize::try_from(self.fields()).expect("a few words"), 0);
        bytes
    }
}

/// A tag as a cell's address holds it: `code`, the tag exclusive-ored
/// with `flip`.
#[derive(Clone, Copy)]
pub(super) struct CodeTag {
    code: ValueId,
    flip: u64,
    /// The greatest code.
    most: u64,
}

impl CodeTag {
    pub(super) fn tag(self, b: &mut Builder<'_>) -> ValueId {
        if self.flip == 0 {
            return self.code;
        }
        let flip = number(b, self.flip);
        b.binary(Binary::Xor, self.code, flip)
    }

    /// One where the tag is `tag`. A code of one bit is itself whether
    /// it is one.
    pub(super) fn equals(self, b: &mut Builder<'_>, tag: u64) -> ValueId {
        let code = tag ^ self.flip;
        if code == 1 && self.most == 1 {
            return self.code;
        }
        let expected = number(b, code);
        b.compare(Relation::Equal, self.code, expected)
    }
}

/// Where a cell's block lies: `past` bytes before `at`.
#[derive(Clone, Copy)]
pub(super) struct Located {
    pub at: ValueId,
    pub past: u64,
}

impl Located {
    /// The place `bytes` into the block.
    pub(super) fn offset(self, bytes: u64) -> Offset {
        Offset::Bytes(i32::try_from(bytes - self.past).expect("checked object layout"))
    }

    /// How far `bytes` into the block lies from `at`.
    pub(super) const fn bytes(self, bytes: u64) -> u64 {
        bytes - self.past
    }
}

/// How many low bits of a block's address are clear: it starts on a word.
const fn address_bits(word_bits: u16) -> u16 {
    match word_bits {
        64 => 3,
        32 => 2,
        _ => 1,
    }
}

/// How many bits hold every number up to `most`.
fn bits(most: u64) -> u16 {
    u16::try_from(u64::BITS - most.leading_zeros()).expect("at most 64")
}

/// Word 0 of a cell that shares it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Shared {
    /// The bytes of a block just large enough.
    size: u64,
    /// The bytes to ask the allocator for, for such a block.
    capacity: u64,
    /// Its mark, tag and variant.
    rest: u64,
}

impl Shared {
    /// A new block holding this word, but for its size where the
    /// allocator left it larger.
    pub(super) fn allocate(self, b: &mut Builder<'_>, blocks: CellBlocks) -> ValueId {
        match blocks {
            CellBlocks::Listed(allocate) => {
                let shared = number(b, self.size | self.rest);
                b.call_one(allocate, &[shared])
            }
            CellBlocks::Marked(allocate) => {
                let cap = number(b, self.capacity);
                let rest = number(b, self.rest);
                b.call_one(allocate, &[cap, rest])
            }
            CellBlocks::InPlace(allocate) => {
                assert!(self.size < 256, "the size is the word's low byte");
                let cap = number(b, self.capacity);
                let object = b.call_one(allocate, &[cap]);
                let size = b.load(Width::Byte, object, Offset::Bytes(0));
                let mark = number(b, 1);
                let marked = b.binary(Binary::Or, size, mark);
                b.store(Width::Byte, object, Offset::Bytes(0), marked);
                let rest = number(b, self.rest >> 8);
                b.store(Width::Byte, object, Offset::Bytes(1), rest);
                object
            }
        }
    }
}

pub(super) struct Library {
    pub allocate: FunctionId,
    pub releases: Releases,
    /// What takes and gives up each kind of claim a field holds.
    pub claims: Claims,
}

const A: Class = Class::Address;
const W: Class = Class::Word;

/// What takes and gives up a claim of each kind, for walking what an object
/// holds.
#[derive(Clone, Copy)]
pub(super) struct Claims {
    pub word_bits: u16,
    pub header: Header,
    pub retain: FunctionId,
    pub naturals: FunctionId,
    pub cells: FunctionId,
    /// Only a program holding sequences has buffers to release.
    pub buffers: Option<FunctionId>,
    /// How a claim is counted where it is taken or given up, where it is.
    pub counting: Option<Counting>,
    pub held: HeldKinds,
}

impl Claims {
    /// Give up a claim of `kind`, known before the program runs.
    pub(super) fn release(self, b: &mut Builder<'_>, kind: u64, value: ValueId) {
        match kind {
            NATURAL => {
                let small = Self::small(b, value);
                b.unless(small, |b| {
                    // A handle names its object one past it.
                    let claim = b.convert(W, value);
                    let one = number(b, 1);
                    let at = b.binary(Binary::Sub, claim, one);
                    let at = b.convert(A, at);
                    self.give(b, Counted::block(at), self.naturals);
                });
            }
            CELL => {
                let value = b.convert(A, value);
                self.release_cell(b, value, self.cells, None);
            }
            BUFFER => {
                let buffers = self
                    .buffers
                    .expect("a buffer is released only where there are any");
                let value = b.convert(A, value);
                self.give(b, Counted::block(value), buffers);
            }
            _ => {}
        }
    }

    /// Give up a claim to the cell `value`, whose address holds `code`
    /// where that is known, which `last` gives up where it may be the
    /// last: a routine of its family, passed the cell, or the release of
    /// its block, passed the block.
    pub(super) fn release_cell(
        self,
        b: &mut Builder<'_>,
        value: ValueId,
        last: FunctionId,
        code: Option<u64>,
    ) {
        let object = self.header.counted(b, value, code, last == self.naturals);
        self.give(b, object, last);
    }

    /// Give up a claim to `object`, which `last` gives up where it may be
    /// the last.
    fn give(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        match self.counting {
            Some(counting) => counting.give(b, object, last),
            None => {
                b.call(last, &[object.passed]);
            }
        }
    }

    /// Give up a claim of a kind read while the program runs, which a
    /// descriptor lists and so is never a scalar's.
    pub(super) fn release_by_kind(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId) {
        let kinds: Vec<u64> = self.held.iter().collect();
        self.choose(b, kind, value, &kinds);
    }

    fn choose(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId, kinds: &[u64]) {
        let Some((&expected, rest)) = kinds.split_first() else {
            return;
        };
        if rest.is_empty() {
            self.release(b, expected, value);
            return;
        }
        let tag = number(b, expected);
        let this = b.compare(Relation::Equal, kind, tag);
        b.if_(
            this,
            &[],
            |b| {
                self.release(b, expected, value);
                b.yield_(&[]);
            },
            |b| {
                self.choose(b, kind, value, rest);
                b.yield_(&[]);
            },
        );
    }

    /// Take another claim to what a leaf of `kind` holds, known or read
    /// while the program runs: none for an immediate natural.
    pub(super) fn claim(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId) {
        let natural = number(b, NATURAL);
        let is_natural = b.compare(Relation::Equal, kind, natural);
        let immediate = b.both(is_natural, |b| Self::small(b, value));
        b.unless(immediate, |b| {
            // A natural's handle names its object one past it; any
            // other claim is the object's address itself.
            let claim = b.convert(W, value);
            let at = b.binary(Binary::Sub, claim, is_natural);
            let at = if self.held.iter().any(|held| held == CELL) {
                self.header.untagged_where(b, at, kind)
            } else {
                at
            };
            let at = b.convert(A, at);
            let object = Counted::block(at);
            match self.counting {
                Some(counting) => counting.take(b, object, self.retain),
                None => {
                    b.call(self.retain, &[object.passed]);
                }
            }
        });
    }

    /// One where a word holds an immediate natural rather than a handle:
    /// where its lowest bit is clear, which a handle's is not.
    fn small(b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let claim = b.convert(Class::Word, value);
        let bit = b.convert(Class::fixed(1), claim);
        let zero = number(b, 0);
        b.compare(Relation::Equal, bit, zero)
    }

    /// Do `each` for every claim the descriptor at `descriptor` lists, of
    /// the object or element whose leaves begin at `at`: with the claim's
    /// kind and what the leaf holds.
    pub(super) fn each(
        self,
        b: &mut Builder<'_>,
        descriptor: ValueId,
        at: ValueId,
        each: &mut dyn FnMut(&mut Builder<'_>, ValueId, ValueId),
    ) {
        let bytes = u64::from(self.word_bits / 8);
        let count = b.load(Width::Word, descriptor, Offset::Words(0));
        let zero = number(b, 0);
        b.loop_(&[zero], &[], |b, state| {
            let claim = state[0];
            let done = b.compare(Relation::Equal, claim, count);
            b.exit_if(done, |b| b.break_(&[]));
            let two = number(b, 2);
            let pair = b.binary(Binary::Mul, claim, two);
            let entry = offset(b, descriptor, pair, bytes);
            let leaf = b.load(Width::Word, entry, Offset::Words(1));
            let kind = b.load(Width::Word, entry, Offset::Words(2));
            let place = byte_offset(b, at, leaf);
            let value = b.load(Width::Word, place, Offset::Words(0));
            each(b, kind, value);
            let one = number(b, 1);
            let next = b.binary(Binary::Add, claim, one);
            b.continue_(&[next]);
        });
    }
}

/// What a program's cells are, for writing their release routines.
#[derive(Clone, Copy)]
pub(super) struct Cells<'a> {
    pub header: Header,
    pub families: &'a Families,
    pub codes: &'a Codes,
    /// Where the program keeps its counted cells in runs of one size.
    pub runs: Option<&'a Runs>,
    pub packed: &'a [Packed],
}

/// Append the cell routines. `buffers` releases a sequence buffer held in a
/// field, and may be declared but not yet defined.
pub(super) fn append(
    program: &mut Program,
    naturals: &NaturalLibrary,
    buffers: Option<FunctionId>,
    word_bits: u16,
    held: HeldKinds,
    cells: Cells<'_>,
) -> Library {
    let claims = Claims {
        word_bits,
        header: cells.header,
        retain: naturals.retain,
        naturals: naturals.release,
        cells: naturals.release,
        buffers,
        counting: naturals.counting,
        held,
    };
    Library {
        allocate: naturals.require(Helper::Allocate),
        releases: Releases::append(program, claims, cells),
        claims,
    }
}

pub(super) fn number(b: &mut Builder<'_>, value: u64) -> ValueId {
    b.constant(W, value)
}

/// The address `words` words past `object`, the count evaluated while the
/// program runs.
pub(super) fn offset(b: &mut Builder<'_>, object: ValueId, words: ValueId, bytes: u64) -> ValueId {
    let bytes = number(b, bytes);
    let distance = b.binary(Binary::Mul, words, bytes);
    byte_offset(b, object, distance)
}

/// The address `bytes` bytes past `object`.
pub(super) fn byte_offset(b: &mut Builder<'_>, object: ValueId, bytes: ValueId) -> ValueId {
    let base = b.convert(W, object);
    let address = b.binary(Binary::Add, base, bytes);
    b.convert(A, address)
}

#[cfg(test)]
mod tests {
    use super::{Header, Layout, Needs, SizeWord};
    use crate::ir::Width;

    const fn shared(size_bits: u16, tag_bits: u16) -> Layout {
        Layout::Shared {
            size_bits,
            tag_bits,
        }
    }

    const fn apart(part: Width) -> Layout {
        Layout::Apart { part }
    }

    const fn address(tag_bits: u16) -> Layout {
        Layout::Address { tag_bits, flip: 0 }
    }

    fn needs(fields: u64, greatest_tag: u64, greatest_variant: u64) -> Needs {
        Needs {
            fields,
            greatest_tag,
            greatest_variant,
            nested: true,
            region_nodes: false,
            flip: 0,
        }
    }

    /// Each row is a word, what the cells need, the layout chosen and
    /// where the fields then begin. A block is at most five words more
    /// than its cell's fields.
    #[test]
    fn header_holds_tag_and_variant_in_the_address_where_they_fit() {
        let cases = [
            (64, needs(1 << 40, 7, 0), address(3), 16),
            (64, needs(16, 3, 1), address(2), 16),
            (64, needs(16, 0, 7), address(0), 16),
            (64, needs(16, 4, 1), shared(32, 16), 16),
            (32, needs(8, 3, 0), address(2), 8),
            (32, needs(8, 1, 1), address(1), 8),
            (32, needs(8, 4, 0), shared(16, 8), 8),
            (16, needs(4, 1, 0), address(1), 4),
            (16, needs(4, 0, 1), address(0), 4),
            (16, needs(4, 2, 0), shared(8, 2), 4),
        ];
        for (word_bits, needs, layout, fields) in cases {
            let header = Header::of(word_bits, needs);
            assert_eq!(header.layout, layout, "{word_bits} {needs:?}");
            assert_eq!(header.fields(), fields, "{word_bits} {needs:?}");
        }
    }

    #[test]
    fn header_shares_word_0_where_size_tag_and_variant_fit() {
        let cases = [
            (64, needs(16, 5, 40), shared(32, 16), 16),
            (64, needs(1 << 31, 65_535, 65_535), shared(32, 16), 16),
            (64, needs(16, 5, 65_536), shared(16, 16), 16),
            (
                64,
                needs(65_488, 65_535, u64::from(u32::MAX)),
                shared(16, 16),
                16,
            ),
            (64, needs(65_496, 5, 65_536), apart(Width::Bits32), 24),
            (64, needs(16, 65_536, 40), apart(Width::Bits32), 24),
            (64, needs(16, 5, 1 << 32), apart(Width::Word), 32),
            (32, needs(8, 255, 255), shared(16, 8), 8),
            (32, needs(8, 255, 65_535), shared(8, 8), 8),
            (32, needs(232, 5, 256), shared(8, 8), 8),
            (32, needs(236, 5, 40), shared(16, 8), 8),
            (32, needs(236, 5, 256), apart(Width::Bits16), 12),
            (32, needs(8, 256, 40), apart(Width::Bits16), 12),
            (32, needs(8, 5, 65_536), apart(Width::Word), 16),
            (16, needs(4, 255, 0), shared(8, 8), 4),
            (16, needs(4, 1, 1), shared(8, 1), 4),
            (16, needs(4, 3, 60), shared(8, 2), 4),
            (16, needs(4, 3, 64), apart(Width::Byte), 6),
            (16, needs(244, 1, 126), shared(8, 1), 4),
            (16, needs(246, 1, 2), apart(Width::Byte), 6),
            (16, needs(4, 5, 256), apart(Width::Word), 8),
        ];
        for (word_bits, needs, layout, fields) in cases {
            let header = Header::of(word_bits, needs);
            assert_eq!(header.layout, layout, "{word_bits} {needs:?}");
            assert_eq!(header.fields(), fields, "{word_bits} {needs:?}");
        }
    }

    /// The tag most families build their cells with fields as is flipped
    /// to a code of zero, and each other tag the same way.
    #[test]
    fn code_flips_the_tag_given_zero() {
        let flipped = Needs {
            flip: 1,
            ..needs(16, 2, 1)
        };
        let header = Header::of(64, flipped);
        let codes: Vec<_> = (0..3).map(|tag| header.code(tag, 0)).collect();
        assert_eq!(codes, [Some(1), Some(0), Some(3)]);
        assert_eq!(header.code(1, 1), Some(4));
        assert_eq!(Header::of(64, needs(16, 8, 0)).code(1, 0), None);
    }

    #[test]
    fn region_nodes_keep_tag_and_variant_apart() {
        let needs = Needs {
            region_nodes: true,
            ..needs(16, 8, 0)
        };
        assert_eq!(Header::of(64, needs).layout, apart(Width::Bits32));
    }

    /// A program whose cells hold no cell builds few, so its allocator
    /// is spared telling them apart.
    #[test]
    fn cells_holding_no_cell_keep_tag_and_variant_apart() {
        let needs = Needs {
            nested: false,
            ..needs(16, 8, 0)
        };
        assert_eq!(Header::of(64, needs).layout, apart(Width::Bits32));
    }

    #[test]
    fn allocator_reads_the_size_bits_of_a_shared_word() {
        let cases = [
            (64, needs(16, 5, 40), SizeWord::Shared { size: 0xffff_fffe }),
            (64, needs(16, 5, 65_536), SizeWord::Shared { size: 0xfffe }),
            (32, needs(8, 5, 256), SizeWord::Shared { size: 0xfe }),
            (32, needs(236, 5, 40), SizeWord::Shared { size: 0xfffe }),
            (16, needs(4, 3, 60), SizeWord::Shared { size: 0xfe }),
            (64, needs(16, 5, 1 << 32), SizeWord::Whole),
            (64, needs(16, 7, 0), SizeWord::Whole),
        ];
        for (word_bits, needs, sizes) in cases {
            assert_eq!(Header::of(word_bits, needs).size_word(), sizes);
        }
    }

    #[test]
    fn known_cell_sets_the_mark_and_its_tag_beside_no_size() {
        let cases: [(u16, Needs, &[u8]); 3] = [
            (
                64,
                needs(16, 5, 40),
                &[
                    1, 0, 0, 0, 3, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255,
                ],
            ),
            (32, needs(8, 5, 40), &[1, 0, 3, 0, 255, 255, 255, 255]),
            (16, needs(4, 3, 60), &[1, 3, 255, 255]),
        ];
        for (word_bits, needs, bytes) in cases {
            assert_eq!(Header::of(word_bits, needs).known(3), bytes);
        }
    }
}
