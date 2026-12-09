//! Translate between list values and the buffer operations that implement them.

use std::rc::Rc;

use crate::ir::cell::{byte_offset, number};
use crate::ir::natural::{Counted, Library};
use crate::ir::packing::Packed;
use crate::ir::{Binary, BufferSlice, Builder, Class, Direction, Offset, TypeId, ValueId, Width};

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

    pub(in crate::ir) fn length<T>(self, leaves: &[T]) -> &T {
        match self {
            Self::Slice => &leaves[2],
        }
    }

    pub(in crate::ir) fn start<T>(self, leaves: &[T]) -> Option<&T> {
        match self {
            Self::Slice => leaves.get(1),
        }
    }

    pub(in crate::ir) fn buffer<T>(self, leaves: &[T]) -> &T {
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

/// What lies before a buffer's elements. The release knows no layout, so the
/// top bit of the capacity says which header a buffer has. No buffer is half
/// the address space, so no capacity needs that bit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::ir) enum Header {
    /// The allocator's size and count, and the capacity.
    Scalar,
    /// Those, the slots counted as holding claims, and the variant.
    Described,
}

impl Header {
    pub(in crate::ir) const fn fields(self, grouped: bool) -> &'static str {
        match (self, grouped) {
            (Self::Scalar, false) => "block size, count, capacity",
            (Self::Scalar, true) => "block size or group marker, count, capacity",
            (Self::Described, false) => {
                "block size, count, capacity and flag, first live slot, end of live slots, variant"
            }
            (Self::Described, true) => {
                "block size or group marker, count, capacity and flag, first live slot, end of live slots, variant"
            }
        }
    }

    pub(in crate::ir) const fn words(self) -> u64 {
        match self {
            Self::Scalar => 3,
            Self::Described => 6,
        }
    }

    /// The header of a buffer laid out in the image holding `count`
    /// elements: immortal, so nothing writes it, frees it or reads its
    /// variant.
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
