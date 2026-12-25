//! Translates between list values and the buffer operations that implement
//! them.

use std::rc::Rc;

use crate::ir::cell::{byte_offset, number};
use crate::ir::natural::{Counted, Library};
use crate::ir::packing::Packed;
use crate::ir::{Binary, BufferSlice, Builder, Class, Direction, Offset, TypeId, ValueId, Width};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::ir) enum StoredList {
    Bounded { max: u8, length: StoredLength },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::ir) enum StoredLength {
    Exact,
    InSlot,
}

impl StoredList {
    pub(in crate::ir) fn bounded(max: u64, exact: bool) -> Option<Self> {
        if max > 15 {
            return None;
        }
        Some(Self::Bounded {
            max: u8::try_from(max).expect("bounded byte length"),
            length: if exact && max != 0 {
                StoredLength::Exact
            } else {
                StoredLength::InSlot
            },
        })
    }

    pub(in crate::ir) const fn bytes(self) -> u8 {
        let Self::Bounded { max, .. } = self;
        max + self.prefix()
    }

    pub(in crate::ir) fn exact_length(self) -> Option<u64> {
        match self {
            Self::Bounded {
                max,
                length: StoredLength::Exact,
            } => Some(u64::from(max)),
            Self::Bounded {
                length: StoredLength::InSlot,
                ..
            } => None,
        }
    }

    const fn prefix(self) -> u8 {
        match self {
            Self::Bounded {
                length: StoredLength::Exact,
                ..
            } => 0,
            Self::Bounded {
                length: StoredLength::InSlot,
                ..
            } => 1,
        }
    }

    pub(in crate::ir) fn read_address(
        self,
        b: &mut Builder,
        slot: ValueId,
        offset: u64,
    ) -> ValueId {
        let offset = number(b, self.address_offset(offset));
        byte_offset(b, slot, offset)
    }

    fn address_offset(self, slot: u64) -> u64 {
        slot + u64::from(self.prefix())
    }

    pub(in crate::ir) fn read_length(self, b: &mut Builder, slot: ValueId, offset: i32) -> ValueId {
        use StoredLength::{Exact, InSlot};
        let Self::Bounded { max, length } = self;
        match length {
            Exact => number(b, u64::from(max)),
            InSlot => b.load(Width::Byte, slot, Offset::Bytes(offset)),
        }
    }

    pub(in crate::ir) fn store(self, b: &mut Builder, slot: ValueId, offset: u64, view: ByteView) {
        let Self::Bounded { max, length } = self;
        if self.prefix() != 0 {
            let at = i32::try_from(offset).expect("checked object layout");
            b.store(Width::Byte, slot, Offset::Bytes(at), view.len);
        }
        let data = self.read_address(b, slot, offset);
        let len = match length {
            StoredLength::Exact => number(b, u64::from(max)),
            StoredLength::InSlot => view.len,
        };
        ByteView { len, ..view }.copy_to(b, data);
    }
}

#[derive(Clone, Copy)]
pub(in crate::ir) struct ByteView {
    pub(in crate::ir) address: ValueId,
    pub(in crate::ir) len: ValueId,
}

impl ByteView {
    pub(in crate::ir) fn slice_base(b: &mut Builder, address: ValueId) -> ValueId {
        let data = b.convert(Class::Word, address);
        let prefix = number(b, Header::Scalar.words() * u64::from(b.word().bits() / 8));
        let base = b.binary(Binary::Sub, data, prefix);
        b.convert(Class::Address, base)
    }

    pub(in crate::ir) fn copy_to(self, b: &mut Builder, destination: ValueId) {
        use crate::ir::block::{Block, BlockKind, Overlap};
        let copy = Block::new(BlockKind::Copy(Overlap::DisjointShort));
        b.block(copy, &[self.address, destination, self.len]);
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum ListForm {
    #[default]
    Slice,
}

impl ListForm {
    pub(in crate::ir) fn declare(self, buffer: TypeId, leaves: &mut Vec<Class>) -> barb::Range {
        match self {
            Self::Slice => barb::index::append_range(leaves, &self.classes(buffer)),
        }
    }

    pub(in crate::ir) const fn length<T>(self, leaves: &[T]) -> &T {
        match self {
            Self::Slice => &leaves[2],
        }
    }

    pub(in crate::ir) fn start<T>(self, leaves: &[T]) -> Option<&T> {
        match self {
            Self::Slice => leaves.get(1),
        }
    }

    pub(in crate::ir) const fn buffer<T>(self, leaves: &[T]) -> &T {
        match self {
            Self::Slice => &leaves[0],
        }
    }

    pub(in crate::ir) fn slice(self, _b: &mut Builder, leaves: &[ValueId]) -> BufferSlice {
        match self {
            Self::Slice => BufferSlice::new(
                *self.buffer(leaves),
                *self.start(leaves).expect("a slice has a start"),
                *self.length(leaves),
            ),
        }
    }

    pub(in crate::ir) fn pack<T>(self, buffer: T, start: T, len: T) -> Rc<[T]> {
        match self {
            Self::Slice => Rc::from([buffer, start, len]),
        }
    }

    pub(in crate::ir) fn classes(self, buffer: TypeId) -> Rc<[Class]> {
        self.pack(Class::Buffer(buffer), Class::Word, Class::Word)
    }

    pub(in crate::ir) const fn description(self) -> &'static str {
        match self {
            Self::Slice => "three words (buffer, start, length)",
        }
    }

    pub(in crate::ir) const fn words(self) -> u64 {
        match self {
            Self::Slice => 3,
        }
    }

    pub(in crate::ir) fn header(self, element: &Packed) -> Header {
        match self {
            Self::Slice if element.managed().next().is_some() => Header::Described,
            Self::Slice => Header::Scalar,
        }
    }

    pub(in crate::ir) const fn step(self, element: &Packed) -> u64 {
        match self {
            Self::Slice => element.size,
        }
    }
}

pub(in crate::ir) const CAPACITY: i32 = 2;

/// The words before a buffer's elements. The routine that releases a buffer
/// doesn't know its layout, so the top bit of the capacity word says which
/// header it has.
///
/// No buffer is half the address space, so no capacity needs that bit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::ir) enum Header {
    /// The allocator's size and count, then the capacity.
    Scalar,
    /// Those of `Scalar`, then the range of slots counted as holding claims,
    /// and the variant.
    Described,
}

impl Header {
    pub(in crate::ir) const fn fields(self) -> &'static str {
        match self {
            Self::Scalar => "block size, count, capacity",
            Self::Described => {
                "block size, count, capacity and flag, first live slot, end of live slots, variant"
            }
        }
    }

    pub(in crate::ir) const fn words(self) -> u64 {
        match self {
            Self::Scalar => 3,
            Self::Described => 6,
        }
    }

    /// Returns the header of a buffer of `count` elements in the image. Its
    /// reference count is the immortal one, so nothing writes the header, frees
    /// the buffer or reads the variant.
    pub(in crate::ir) fn known(self, count: u64, word_bits: u16) -> Vec<u64> {
        let immortal = u64::MAX >> (64 - word_bits);
        match self {
            Self::Scalar => vec![0, immortal, count],
            Self::Described => {
                let capacity = count | 1 << (word_bits - 1);
                vec![0, immortal, capacity, 0, count, 0]
            }
        }
    }

    pub(in crate::ir) fn capacity(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        word_bits: u16,
    ) -> ValueId {
        let word = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
        match self {
            Self::Scalar => word,
            Self::Described => {
                let mask = number(b, (1 << (word_bits - 1)) - 1);
                b.binary(Binary::And, word, mask)
            }
        }
    }

    pub(in crate::ir) fn store_capacity(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        capacity: ValueId,
        word_bits: u16,
    ) {
        let word = match self {
            Self::Scalar => capacity,
            Self::Described => {
                let mark = number(b, 1 << (word_bits - 1));
                b.binary(Binary::Or, capacity, mark)
            }
        };
        b.store(Width::Word, buffer, Offset::Words(CAPACITY), word);
    }

    pub(in crate::ir) fn is_described(
        b: &mut Builder<'_>,
        buffer: ValueId,
        word_bits: u16,
    ) -> ValueId {
        let word = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
        b.shift(Class::Word, Direction::Down, word, word_bits - 1)
    }
}

impl ListForm {
    pub(in crate::ir) fn read(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: &Packed,
        index: ValueId,
        word_bits: u16,
    ) -> ValueId {
        let stride = number(b, self.step(element));
        match self {
            Self::Slice => element_at(b, buffer, self.header(element), stride, index, word_bits),
        }
    }
}
pub(in crate::ir) fn element_at(
    b: &mut Builder<'_>,
    object: ValueId,
    header: Header,
    stride: ValueId,
    index: ValueId,
    word_bits: u16,
) -> ValueId {
    let header = number(b, header.words() * u64::from(word_bits / 8));
    let skipped = b.binary(Binary::Mul, index, stride);
    let bytes = b.binary(Binary::Add, header, skipped);
    byte_offset(b, object, bytes)
}

impl ListForm {
    pub(in crate::ir) fn write(
        self,
        b: &mut Builder,
        at: ValueId,
        packed: &Packed,
        fields: &[ValueId],
    ) {
        match self {
            Self::Slice => packed.write(b, at, 0, fields),
        }
    }

    pub(in crate::ir) fn claim(self, b: &mut Builder, library: &Library, buffer: ValueId) {
        match self {
            Self::Slice => library.retain_object(b, Counted::block(buffer)),
        }
    }

    pub(in crate::ir) fn release(
        self,
        b: &mut Builder,
        library: &Library,
        buffer: ValueId,
        last: crate::ir::FunctionId,
    ) {
        match self {
            Self::Slice => library.release_object(b, Counted::block(buffer), last),
        }
    }
}
