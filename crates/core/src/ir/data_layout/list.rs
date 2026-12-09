//! Translate between list values and the buffer operations that implement them.

use std::rc::Rc;

use crate::ir::cell::Claims;
use crate::ir::cell::{byte_offset, number};
use crate::ir::packing::Packed;
use crate::ir::{Binary, BufferSlice, Builder, Class, Offset, TypeId, ValueId};

pub(in crate::ir) const fn stored_buffer_capacity() -> bool {
    super::switches::STORED_BUFFER_CAPACITY || super::switches::PACKED_HEAP_BUFFERS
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

    pub(in crate::ir) fn header(self, element: &Packed, compact: bool) -> Header {
        let described = element.managed().next().is_some();
        if compact && super::switches::PACKED_HEAP_BUFFERS {
            return if described {
                Header::HeapDescribed
            } else {
                Header::HeapScalar(8u64.next_multiple_of(element.align))
            };
        }
        if compact && stored_buffer_capacity() {
            return if described {
                Header::StoredDescribed
            } else {
                Header::StoredScalar(8u64.next_multiple_of(element.align))
            };
        }
        match (self, compact, described) {
            (Self::Slice, false, false) => Header::Scalar,
            (Self::Slice, false, true) => Header::Described,
            (Self::Slice, true, false) => {
                Header::CompactScalar(4u64.next_multiple_of(element.align))
            }
            (Self::Slice, true, true) => Header::CompactDescribed,
        }
    }

    pub(in crate::ir) const fn step(self, element: &Packed) -> u64 {
        match self {
            Self::Slice => element.size,
        }
    }
}

pub(in crate::ir) const CAPACITY: i32 = 2;

/// What lies before a buffer's elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::ir) enum Header {
    /// The allocator's size and count, and the capacity.
    Scalar,
    /// Those, the slots counted as holding claims, and the variant.
    Described,
    /// A four-byte count and padding for the elements' alignment.
    CompactScalar(u64),
    /// The compact count, the live bounds and the variant, in whole words.
    CompactDescribed,
    /// A count and capacity of four bytes each, padded to the element alignment.
    StoredScalar(u64),
    /// The compact count, the live bounds, the variant and the capacity.
    StoredDescribed,
    /// The arena size and the reference count share the first word.
    HeapScalar(u64),
    /// The same first word, followed by the live bounds and variant.
    HeapDescribed,
}

impl Header {
    pub(in crate::ir) const fn fields(self) -> &'static str {
        match self {
            Self::Scalar => "block size, count, capacity",
            Self::Described => {
                "block size, count, capacity and flag, first live slot, end of live slots, variant"
            }
            Self::CompactScalar(_) => "count",
            Self::CompactDescribed => "count, first live slot, end of live slots, variant",
            Self::StoredScalar(_) => "count, capacity",
            Self::StoredDescribed => "count, first live slot, end of live slots, variant, capacity",
            Self::HeapScalar(_) => "block size, count",
            Self::HeapDescribed => "block size, count, first live slot, end of live slots, variant",
        }
    }

    pub(in crate::ir) const fn bytes(self, word: u64) -> u64 {
        match self {
            Self::Scalar => 3 * word,
            Self::Described => 6 * word,
            Self::CompactScalar(bytes) | Self::StoredScalar(bytes) | Self::HeapScalar(bytes) => {
                bytes
            }
            Self::CompactDescribed | Self::HeapDescribed => 4 * word,
            Self::StoredDescribed => 5 * word,
        }
    }

    /// The header in the image. An immortal buffer is never written, freed
    /// or asked which variant it holds.
    pub(in crate::ir) fn known(self, count: u64, word_bits: u16) -> Vec<u8> {
        let word = usize::from(word_bits / 8);
        let immortal = u64::MAX >> (64 - word_bits);
        if self.on_heap() {
            return self.packed_constant();
        }
        let words = match self {
            Self::Scalar => vec![0, immortal, count],
            Self::Described => {
                let capacity = count | 1 << (word_bits - 1);
                vec![0, immortal, capacity, 0, count, 0]
            }
            Self::CompactScalar(_)
            | Self::CompactDescribed
            | Self::StoredScalar(_)
            | Self::StoredDescribed => {
                let len = usize::try_from(self.bytes(u64::from(word_bits / 8))).expect("a header");
                let mut data = vec![0; len];
                data[..4].copy_from_slice(&u32::MAX.to_le_bytes());
                return data;
            }
            Self::HeapScalar(_) | Self::HeapDescribed => unreachable!(),
        };
        words
            .iter()
            .flat_map(|value| value.to_le_bytes()[..word].to_vec())
            .collect()
    }

    fn packed_constant(self) -> Vec<u8> {
        use crate::ir::natural::packed_buffer::{DESCRIBED, PLAIN};
        let mut data = vec![0; usize::try_from(self.bytes(8)).expect("a header")];
        let mark = if self == Self::HeapDescribed {
            DESCRIBED
        } else {
            PLAIN
        };
        data[..4].copy_from_slice(&mark.to_le_bytes()[..4]);
        data[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        data
    }

    pub(in crate::ir) const fn field(self, legacy: i32) -> Offset {
        match self {
            Self::CompactDescribed | Self::StoredDescribed | Self::HeapDescribed => {
                Offset::Words(legacy - 2)
            }
            _ => Offset::Words(legacy),
        }
    }

    pub(in crate::ir) const fn compact(self) -> bool {
        self.queried()
            || self.on_heap()
            || matches!(self, Self::StoredScalar(_) | Self::StoredDescribed)
    }

    pub(in crate::ir) const fn queried(self) -> bool {
        matches!(self, Self::CompactScalar(_) | Self::CompactDescribed)
    }

    pub(in crate::ir) const fn on_heap(self) -> bool {
        matches!(self, Self::HeapScalar(_) | Self::HeapDescribed)
    }
}

impl ListForm {
    pub(in crate::ir) fn read(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: &Packed,
        index: ValueId,
        (word_bits, compact): (u16, bool),
    ) -> ValueId {
        let stride = number(b, self.step(element));
        match self {
            Self::Slice => element_at(
                b,
                buffer,
                self.header(element, compact),
                stride,
                index,
                word_bits,
            ),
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
    let header = number(b, header.bytes(u64::from(word_bits / 8)));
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

    pub(in crate::ir) fn claim(self, b: &mut Builder, claims: Claims, buffer: ValueId) {
        match self {
            Self::Slice => claims.take_buffer(b, buffer),
        }
    }

    pub(in crate::ir) fn release(
        self,
        b: &mut Builder,
        claims: Claims,
        buffer: ValueId,
        last: crate::ir::FunctionId,
    ) {
        match self {
            Self::Slice => claims.give_buffer(b, buffer, last),
        }
    }
}
