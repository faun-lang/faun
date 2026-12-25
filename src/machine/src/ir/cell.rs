//! The memory layout of cells, and the routines that release them.
//!
//! A cell is a block of the runtime's heap, so its first two words are the
//! block's size in bytes and its reference count. Its fields follow, laid out
//! by [`super::packing`]. A cell also records its constructor's tag, and a
//! variant that tells apart shapes built with the same tag. [`Header`] decides
//! where these two go: in the low bits of the cell's address, which are zero in
//! every block's address, beside the size in word 0, or after the count.
//!
//! A release routine has to know which fields hold claims, so each [`Family`]
//! of cells has a routine of its own. Families that are released in the same
//! way share one. If no field of a family holds a claim, its cells are released
//! by freeing the block.

mod codes;
mod family;
#[cfg(test)]
mod family_tests;
mod nest;
mod release;
mod runs;
pub(super) use codes::Codes;
pub(super) use family::{Built, Families, Family};
pub(super) use nest::{Member, Nest};
pub(super) use release::Releases;
pub(super) use runs::Runs;

use super::data_layout::{Cause, TAG_IN_ADDRESS};
use super::natural::{
    CellBlocks, Counted, Counting, Helper, Library as NaturalLibrary, SizeWord, block_bytes,
    most_block_bytes,
};
use super::packing::{BUFFER, CELL, NATURAL, Packed};
use super::{
    Binary, Builder, Class, Direction, FunctionId, Offset, Program, Relation, ValueId, Width,
};

/// The place of the tag and the variant in a cell. All cells of a program use
/// the same one, because a tag is read before the cell's shape is known.
#[derive(Clone, Copy, Debug)]
pub(super) struct Header {
    word_bits: u16,
    layout: Layout,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Layout {
    /// Both are in the low bits of the cell's address, so word 0 holds only the
    /// block's size. The tag is lowest, exclusive-ored with `flip`.
    ///
    /// A block starts on a word boundary, which leaves three free bits with
    /// 8-byte words, two with 4-byte words and one with 2-byte words. `flip` is
    /// the most common tag among cells with fields. Its code is then zero, so
    /// the addresses of those cells are also the addresses of their blocks.
    Address { tag_bits: u16, flip: u64 },
    /// Both are in word 0. The size takes the lowest `size_bits`, and its bit 0
    /// is set as a mark. The tag takes the next `tag_bits` and the variant the
    /// rest. The fields follow the count.
    Shared { size_bits: u16, tag_bits: u16 },
    /// The tag and then the variant follow the count, each `part` wide.
    Apart { part: Width },
}

/// The properties of a program's cells that decide their [`Header`].
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Needs {
    /// The most bytes that the fields of a counted cell take.
    pub fields: u64,
    pub greatest_tag: u64,
    pub greatest_variant: u64,
    /// Whether some counted cell holds another cell. Such a type can build any
    /// number of small cells.
    ///
    /// Saving a word in each is then worth the extra work for the allocator,
    /// which has to mask word 0 to read a cell's size.
    pub nested: bool,
    /// Whether a region builds nodes that keep a tag. These nodes start at the
    /// tag, without the size and count. Their fields must be as far from the
    /// tag as in a counted cell, so the tag can't share word 0.
    pub region_nodes: bool,
    /// The tag whose code is zero if the address holds the tag.
    pub flip: u32,
}

pub(super) struct HeaderChoice {
    pub header: Header,
    pub rejected_address: Option<Cause>,
    pub rejected_shared: Option<Cause>,
}

impl Header {
    /// Returns the smallest header that `needs` allows, without the reasons for
    /// rejecting the others.
    #[cfg(test)]
    pub(super) fn of(word_bits: u16, needs: Needs) -> Self {
        Self::choose(word_bits, needs).header
    }

    pub(super) fn choose(word_bits: u16, needs: Needs) -> HeaderChoice {
        let tag_bits = bits(needs.greatest_tag);
        let needed = tag_bits + bits(needs.greatest_variant);
        let available = address_bits(word_bits);
        let address = if !TAG_IN_ADDRESS {
            Cause::Disabled("TAG_IN_ADDRESS")
        } else if needed > available {
            Cause::AddressBits { needed, available }
        } else {
            let flip = u64::from(needs.flip);
            assert!(flip >> tag_bits == 0, "the tag flipped is one of the tags");
            return HeaderChoice {
                header: Self {
                    word_bits,
                    layout: Layout::Address { tag_bits, flip },
                },
                rejected_address: None,
                rejected_shared: None,
            };
        };
        let (layout, rejected_shared) = match Self::shared_layout(word_bits, needs) {
            Ok(layout) => (layout, None),
            Err(cause) => (
                Self::apart(word_bits, needs.greatest_tag.max(needs.greatest_variant)),
                Some(cause),
            ),
        };
        HeaderChoice {
            header: Self { word_bits, layout },
            rejected_address: Some(address),
            rejected_shared,
        }
    }

    fn shared_layout(word_bits: u16, needs: Needs) -> Result<Layout, Cause> {
        if !needs.nested {
            return Err(Cause::NoNestedCells);
        }
        if needs.region_nodes {
            return Err(Cause::HeadedRegion);
        }
        let word = u64::from(word_bits / 8);
        let block = most_block_bytes(Self::capacity_past(2 * word, needs.fields, word), word);
        Self::shared_layouts(word_bits, needs.greatest_tag)
            .into_iter()
            .find(|&(size_bits, tag_bits)| {
                block >> size_bits == 0
                    && needs.greatest_tag >> tag_bits == 0
                    && needs.greatest_variant >> (word_bits - size_bits - tag_bits) == 0
            })
            .map(|(size_bits, tag_bits)| Layout::Shared {
                size_bits,
                tag_bits,
            })
            .ok_or(Cause::SharedWordBits)
    }

    pub(super) const fn layout(self) -> Layout {
        self.layout
    }

    /// Returns the ways to split word 0 into size and tag bits, in the order to
    /// try them.
    ///
    /// With words of 32 bits or more, each part is whole bytes, so one narrow
    /// load reads it. The first choice also puts the tag and the variant in
    /// half a word together, so one store writes both into a reused block.
    fn shared_layouts(word_bits: u16, greatest_tag: u64) -> Vec<(u16, u16)> {
        match word_bits {
            64 => vec![(32, 16), (16, 16)],
            32 => vec![(16, 8), (8, 8)],
            _ => {
                let tag_bits = u16::try_from(greatest_tag.bit_width())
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

    pub(super) const fn is_in_address(self) -> bool {
        matches!(self.layout, Layout::Address { .. })
    }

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

    /// Returns the offset of a cell's first field from its start, in bytes.
    pub(super) fn fields(self) -> u64 {
        match self.layout {
            Layout::Address { .. } | Layout::Shared { .. } => 2 * self.word_bytes(),
            Layout::Apart { part } => {
                2 * self.word_bytes() + 2 * u64::from(part.bytes(self.word_bits))
            }
        }
    }

    /// Returns the bytes to request from the allocator for a cell with `fields`
    /// bytes of fields.
    ///
    /// Every block already has three words, so only the rest is requested. The
    /// result is at least 1, because a request for zero returns the shared
    /// empty object.
    pub(super) fn capacity(self, fields: u64) -> u64 {
        Self::capacity_past(self.fields(), fields, self.word_bytes())
    }

    fn capacity_past(fields_at: u64, fields: u64, word: u64) -> u64 {
        (fields_at + fields).saturating_sub(3 * word).max(1)
    }

    /// Returns how the allocator reads the size from word 0 of a block in use.
    pub(super) const fn size_word(self) -> SizeWord {
        match self.layout {
            Layout::Shared { size_bits, .. } => SizeWord::Shared {
                size: (1 << size_bits) - 2,
            },
            Layout::Address { .. } | Layout::Apart { .. } => SizeWord::Whole,
        }
    }

    /// Returns the value of a cell in `block` with this tag and variant.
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

    /// Returns the block of the cell `value`. If the address holds the tag and
    /// `code` is known, the block starts `code` bytes before `value`. If the
    /// code is unknown, its bits are masked off.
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

    /// Returns `value` in the form that counting code needs. The routine for
    /// the last claim gets the cell's block if `to_block` is set, and the cell
    /// itself otherwise.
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

    /// Returns the low bits of the cell's address, which hold its tag and
    /// variant if the address holds the tag.
    pub(super) fn code_of_value(self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let at = b.convert(W, value);
        let mask = number(b, (1 << address_bits(self.word_bits)) - 1);
        b.binary(Binary::And, at, mask)
    }

    /// Returns the code that the address of such a cell holds, or `None` if
    /// addresses hold no code.
    ///
    /// A tag that doesn't fit also gives `None`. No cell is built with such a
    /// tag, so a match arm for it never runs.
    pub(super) fn code(self, tag: u32, variant: u64) -> Option<u64> {
        let Layout::Address { tag_bits, flip } = self.layout else {
            return None;
        };
        let code = (u64::from(tag) ^ flip) | variant << tag_bits;
        (code >> address_bits(self.word_bits) == 0).then_some(code)
    }

    /// Reads the code of the tag from the address of `object`, or returns
    /// `None` if addresses don't hold the tag.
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

    /// Reads `count` bits of word 0 of `object`, starting at bit `from`. Whole
    /// bytes take one narrow load. Other fields must be within one byte.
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

    /// Returns word 0 of a new cell with `fields` bytes of fields, or `None` if
    /// the tag and variant are apart from it.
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

    /// Stores the tag and variant of a cell built in an existing block. If
    /// cells share word 0, the block must be a reused cell's, whose word 0
    /// still has the size and the mark. Otherwise any block will do.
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

    /// Stores the tag and variant next to the size.
    ///
    /// One narrow store writes both if they are 8, 16 or 32 bits together.
    /// Otherwise each needs a store of its own, and [`Self::shared_layouts`]
    /// makes both whole bytes in that case.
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

    /// Returns word 0 of a cell without its size.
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

    /// Returns the bytes of a constant cell, from its start to its fields. Its
    /// count is immortal, so it is never released. Its variant and size are
    /// therefore never read, and are zero here.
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

/// The tag of a cell as its address holds it: `code` is the tag exclusive-ored
/// with `flip`.
#[derive(Clone, Copy)]
pub(super) struct CodeTag {
    code: ValueId,
    flip: u64,
    /// The greatest code that the tag's bits can hold.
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

    /// Returns 1 if the tag is `tag`, and 0 otherwise. If the code is a single
    /// bit and 1 is expected, the code is already the answer.
    pub(super) fn equals(self, b: &mut Builder<'_>, tag: u64) -> ValueId {
        let code = tag ^ self.flip;
        if code == 1 && self.most == 1 {
            return self.code;
        }
        let expected = number(b, code);
        b.compare(Relation::Equal, self.code, expected)
    }
}

/// The place of a cell's block, which starts `past` bytes before `at`.
#[derive(Clone, Copy)]
pub(super) struct Located {
    pub at: ValueId,
    pub past: u64,
}

impl Located {
    /// Returns the offset from `at` of the byte `bytes` into the block.
    pub(super) fn offset(self, bytes: u64) -> Offset {
        Offset::Bytes(i32::try_from(bytes - self.past).expect("checked object layout"))
    }

    /// Returns the same distance as [`Self::offset`], as a number.
    pub(super) const fn bytes(self, bytes: u64) -> u64 {
        bytes - self.past
    }
}

/// Returns how many low bits of a block's address are zero. Blocks start on a
/// word boundary.
const fn address_bits(word_bits: u16) -> u16 {
    match word_bits {
        64 => 3,
        32 => 2,
        _ => 1,
    }
}

/// Returns how many bits are needed to hold every number up to `most`.
fn bits(most: u64) -> u16 {
    u16::try_from(most.bit_width()).expect("at most 64")
}

/// The parts of word 0 of a new cell, and the request for its block.
#[derive(Clone, Copy, Debug)]
pub(super) struct Shared {
    /// The size in bytes of the smallest block that fits.
    size: u64,
    /// The bytes to request from the allocator for such a block.
    capacity: u64,
    /// The mark, the tag and the variant.
    rest: u64,
}

impl Shared {
    /// Allocates a block with this word 0. If the allocator returned a larger
    /// block, word 0 keeps that block's size.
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
    pub claims: Claims,
}

const A: Class = Class::Address;
const W: Class = Class::Word;

/// The routine to call when a claim may be an object's last. It is the release
/// routine of the object's family, or the one that only frees a block. `code`
/// is the code in a cell's address, if it is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Last {
    pub routine: FunctionId,
    pub code: Option<u64>,
}

/// The code and routines that take and release claims.
#[derive(Clone, Copy)]
pub(super) struct Claims {
    pub header: Header,
    pub retain: FunctionId,
    /// The release routine for a block that holds no claims.
    pub naturals: FunctionId,
    /// How to count inline. If it is `None`, every claim is counted by a call.
    pub counting: Option<Counting>,
}

impl Claims {
    /// Releases the claim that a leaf holds. `kind` says what `value` is.
    /// `last` is used if it is a cell or a buffer.
    pub(super) fn release(self, b: &mut Builder<'_>, kind: u64, value: ValueId, last: Last) {
        match kind {
            NATURAL => {
                let small = Self::small(b, value);
                b.unless(small, |b| {
                    let at = Self::natural(b, value);
                    self.give(b, Counted::block(at), self.naturals);
                });
            }
            CELL => {
                let value = b.convert(A, value);
                let to_block = last.routine == self.naturals;
                let object = self.header.counted(b, value, last.code, to_block);
                self.give(b, object, last.routine);
            }
            BUFFER => {
                let value = b.convert(A, value);
                self.give(b, Counted::block(value), last.routine);
            }
            _ => {}
        }
    }

    /// Releases an element that a list replaces. The result is the same as with
    /// [`Self::release`]: a constant, such as the `Bottom` that a `replace`
    /// leaves, has an immortal count and isn't written to.
    pub(super) fn release_replaced(
        self,
        b: &mut Builder<'_>,
        kind: u64,
        value: ValueId,
        last: Last,
    ) {
        let Some(counting) = self.counting else {
            return self.release(b, kind, value, last);
        };
        match kind {
            CELL => {
                let value = b.convert(A, value);
                let to_block = last.routine == self.naturals;
                let object = self.header.counted(b, value, last.code, to_block);
                counting.give_held(b, object, last.routine);
            }
            BUFFER => {
                let value = b.convert(A, value);
                counting.give_held(b, Counted::block(value), last.routine);
            }
            _ => self.release(b, kind, value, last),
        }
    }

    /// Releases a claim to `object`, calling `last` if it may be the last
    /// claim.
    fn give(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        match self.counting {
            Some(counting) => counting.give(b, object, last),
            None => {
                b.call(last, &[object.passed]);
            }
        }
    }

    /// Takes another claim to the value of a leaf. An immediate natural has no
    /// claims, so nothing happens to it. `code` is the code in a cell's
    /// address, if it is known.
    pub(super) fn retain(self, b: &mut Builder<'_>, kind: u64, value: ValueId, code: Option<u64>) {
        match kind {
            NATURAL => {
                let small = Self::small(b, value);
                b.unless(small, |b| {
                    let at = Self::natural(b, value);
                    self.take(b, Counted::block(at));
                });
            }
            CELL => {
                let value = b.convert(A, value);
                let object = self.header.counted(b, value, code, true);
                self.take(b, object);
            }
            BUFFER => {
                let value = b.convert(A, value);
                self.take(b, Counted::block(value));
            }
            _ => {}
        }
    }

    fn take(self, b: &mut Builder<'_>, object: Counted) {
        match self.counting {
            Some(counting) => counting.take(b, object, self.retain),
            None => {
                b.call(self.retain, &[object.passed]);
            }
        }
    }

    /// Returns the address of a natural's object. A handle is one more than
    /// that address.
    fn natural(b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let claim = b.convert(W, value);
        let one = number(b, 1);
        let at = b.binary(Binary::Sub, claim, one);
        b.convert(A, at)
    }

    /// Returns 1 if a word holds an immediate natural, whose lowest bit is
    /// clear. The lowest bit of a handle is set.
    fn small(b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let claim = b.convert(Class::Word, value);
        let bit = b.convert(Class::fixed(1), claim);
        let zero = number(b, 0);
        b.compare(Relation::Equal, bit, zero)
    }
}

/// The facts about a program's cells that their release routines are written
/// from.
#[derive(Clone, Copy)]
pub(super) struct Cells<'a> {
    pub header: Header,
    pub families: &'a Families,
    pub codes: &'a Codes,
    /// The runs that counted cells are kept in, if the program uses them.
    pub runs: Option<&'a Runs>,
    pub packed: &'a [Packed],
}

/// Defines the routines that release cells, and declares those that release
/// buffers, which [`super::sequence::append`] defines.
pub(super) fn append(
    program: &mut Program,
    naturals: &NaturalLibrary,
    cells: Cells<'_>,
) -> Library {
    let claims = Claims {
        header: cells.header,
        retain: naturals.retain,
        naturals: naturals.release,
        counting: naturals.counting,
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

    /// Each row has the word size, the needs, the expected layout and the
    /// offset of the first field. A block is at most five words larger than its
    /// cell's fields.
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

    /// With `flip` 1, tag 1 has the code 0. The other tags are exclusive-ored
    /// with 1 too.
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
        assert_eq!(header.code(8, 0), None, "no tag past the address's bits");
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

    /// If no cell holds another, a program builds few cells. The allocator then
    /// doesn't have to mask their sizes.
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
