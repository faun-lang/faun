//! Machine IR values and IDs are created through [`super::Program`].
//! IDs refer to pools owned by that program.

use std::num::NonZeroU64;

use barb::Bounds;
pub use barb::index::Range;
use barb::index::index;
use barb::places::{PlaceId, SourceLine};

index!(pub ValueId, DataId, FunctionId, RegionId, Symbol, ShapeId, KnownId, TypeId);

impl TypeId {
    /// What a shape's leaf says of a cell or buffer: that it is one, and
    /// nothing of what it holds. No value is of this type.
    pub const ERASED: Self = Self(u32::MAX);
}

/// What the cells or buffers of one type hold.
///
/// A shape says how one object is laid out, and a type says which objects
/// a value may be: the cells one source type's constructors build, or the
/// buffers one sequence type's elements are put in. A slot type is built
/// as nothing itself: a value of one is an object of one of its members,
/// as where one slot of a sum held by value carries a string in one
/// constructor and a list in another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub name: Box<str>,
    pub holds: Holds,
    /// The types a value of a slot type may be, in order; none for a type
    /// that is built.
    pub members: Box<[TypeId]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    Cells,
    Elements(super::ListForm),
}

/// Separating immutable data lets targets omit unused writable regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Data,
    Globals,
}

/// Legalization gives a static object the same layout as a runtime object.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Known {
    /// Buffers have no tag.
    pub tag: Option<u32>,
    pub shape: ShapeId,
    /// Cells have a count of one.
    pub count: u32,
    pub leaves: KnownLeaves,
}

/// Numeric leaves share a single byte width and are stored little-endian.
/// Equal objects use the same representation so they can be interned.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KnownLeaves {
    Numbers { bytes: Box<[u8]>, width: u8 },
    Mixed(Box<[KnownLeaf]>),
}

impl KnownLeaves {
    #[must_use]
    pub fn new(leaves: Vec<KnownLeaf>) -> Self {
        let numbers: Option<Vec<u64>> = leaves
            .iter()
            .map(|leaf| match leaf {
                KnownLeaf::Number(n) => Some(*n),
                _ => None,
            })
            .collect();
        numbers.map_or_else(
            || Self::Mixed(leaves.into()),
            |numbers| Self::numbers(&numbers),
        )
    }

    /// Pack numbers at the byte width of the largest.
    ///
    /// # Panics
    /// Never, because every number fits in eight bytes.
    #[must_use]
    pub fn numbers(numbers: &[u64]) -> Self {
        let widest = numbers.iter().copied().max().unwrap_or(0);
        let width = u8::try_from(widest.bit_width().div_ceil(8).max(1))
            .expect("a number of at most eight bytes");
        let bytes = numbers
            .iter()
            .flat_map(|n| n.to_le_bytes()[..usize::from(width)].to_vec())
            .collect();
        Self::Numbers { bytes, width }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        match self {
            Self::Numbers { bytes, width } => bytes.len() / usize::from(*width),
            Self::Mixed(leaves) => leaves.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn iter(&self) -> impl Iterator<Item = KnownLeaf> + '_ {
        let (numbers, mixed) = match self {
            Self::Numbers { bytes, width } => (Some(known_leaves(bytes, *width)), None),
            Self::Mixed(leaves) => (None, Some(leaves.iter().cloned())),
        };
        numbers
            .into_iter()
            .flatten()
            .map(KnownLeaf::Number)
            .chain(mixed.into_iter().flatten())
    }

    #[must_use]
    pub fn names_objects(&self) -> bool {
        match self {
            Self::Numbers { .. } => false,
            Self::Mixed(leaves) => leaves
                .iter()
                .any(|leaf| matches!(leaf, KnownLeaf::Object(_))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KnownLeaf {
    Number(u64),
    /// The magnitude uses little-endian bytes.
    Natural(Box<[u8]>),
    Object(KnownId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub origin: Origin,
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Class {
    /// Legalization owns object layout and addresses.
    Cell(TypeId),
    Buffer(TypeId),
    Natural,
    Word,
    /// Values fit their width, except where [`Self::wraps`] applies.
    /// A value known to be zero remains a scalar even at zero bits.
    Bounded(Bounds),
    Address,
    /// The address of a frame slot. It lives no longer than the activation
    /// whose frame holds it, so it is never stored, returned or converted.
    Frame(super::Slot),
}

impl std::fmt::Debug for Class {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Cell(ty) => write!(formatter, "Cell({})", ty.0),
            Self::Buffer(ty) => write!(formatter, "Buffer({})", ty.0),
            Self::Natural => formatter.write_str("Natural"),
            Self::Word => formatter.write_str("Word"),
            Self::Bounded(bounds) => formatter.debug_tuple("Held").field(bounds).finish(),
            Self::Address => formatter.write_str("Address"),
            Self::Frame(slot) => write!(formatter, "Frame({slot:?})"),
        }
    }
}

impl Class {
    /// A number known to be zero.
    pub const ZERO: Self = Self::fixed(0);

    #[must_use]
    pub const fn fixed(bits: u16) -> Self {
        Self::Bounded(Bounds::new(
            0,
            Some(if bits >= 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            }),
        ))
    }

    /// Every number this class has and every one below them: what a value
    /// divided, shifted down or counted down from one of this class can be.
    #[must_use]
    pub const fn down_to_zero(self) -> Self {
        match self {
            Self::Bounded(bounds) => Self::Bounded(Bounds::new(0, bounds.high)),
            class => class,
        }
    }

    /// Every number as wide as this class's: what two calculations of one
    /// number are both held as, whatever range each was given.
    #[must_use]
    pub fn whole_width(self) -> Self {
        self.width()
            .map_or_else(|| self.down_to_zero(), Self::fixed)
    }

    #[must_use]
    pub const fn facts(self) -> Option<Bounds> {
        match self {
            Self::Bounded(facts) => Some(facts),
            Self::Cell(_)
            | Self::Buffer(_)
            | Self::Natural
            | Self::Word
            | Self::Address
            | Self::Frame(_) => None,
        }
    }

    /// A number, of any width: not an object or an address.
    #[must_use]
    pub const fn is_number(self) -> bool {
        match self {
            Self::Natural | Self::Word | Self::Bounded(_) => true,
            Self::Cell(_) | Self::Buffer(_) | Self::Address | Self::Frame(_) => false,
        }
    }

    #[must_use]
    pub const fn is_frame(self) -> bool {
        matches!(self, Self::Frame(_))
    }

    #[must_use]
    pub const fn is_cell(self) -> bool {
        matches!(self, Self::Cell(_))
    }

    #[must_use]
    pub const fn is_buffer(self) -> bool {
        matches!(self, Self::Buffer(_))
    }

    /// A cell or a buffer.
    #[must_use]
    pub const fn is_object(self) -> bool {
        matches!(self, Self::Cell(_) | Self::Buffer(_))
    }

    /// The type of a cell or a buffer.
    #[must_use]
    pub const fn object_type(self) -> Option<TypeId> {
        match self {
            Self::Cell(ty) | Self::Buffer(ty) => Some(ty),
            Self::Natural | Self::Word | Self::Bounded(_) | Self::Address | Self::Frame(_) => None,
        }
    }

    /// The class as a shape's leaf holds it: a cell or buffer of no type
    /// in particular.
    #[must_use]
    pub const fn erased(self) -> Self {
        match self {
            Self::Cell(_) => Self::Cell(TypeId::ERASED),
            Self::Buffer(_) => Self::Buffer(TypeId::ERASED),
            class => class,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binary {
    Add,
    /// Lowering uses this for natural predecessors only on nonzero branches.
    Sub,
    /// The result class may be narrower than the operand classes.
    Monus,
    Mul,
    /// Requires a target that can multiply two words into two words.
    MulHigh,
    /// `Div(x, 0) = 0`.
    Div,
    /// `Mod(x, 0) = x`.
    Mod,
    And,
    Or,
    Xor,
    /// The result follows the same fit requirement as multiplication: it
    /// must fit its class, unless [`Class::wraps`] applies and the count is
    /// below the width, where the bits moved past the width are dropped.
    /// By the width or more only zero fits, at any class: an instruction
    /// moves by the count modulo its width.
    ShiftUp,
    /// Returns zero when the distance is at least the value’s width.
    ShiftDown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Relation {
    Equal,
    /// Compares unsigned bit patterns.
    Less,
    /// True when unordered or the first value is at most the second.
    FloatNotAbove(barb::float::Format),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    Up,
    Down,
}

/// Loads zero-extend, and stores write the low bytes of the value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Width {
    Byte,
    Bits16,
    Bits32,
    /// Only where a word is narrower, for a number a target holds whole.
    Bits64,
    Word,
}

impl Width {
    #[must_use]
    pub const fn bytes(self, word_bits: u16) -> u16 {
        match self {
            Self::Byte => 1,
            Self::Bits16 => 2,
            Self::Bits32 => 4,
            Self::Bits64 => 8,
            Self::Word => word_bits / 8,
        }
    }
}

/// Word offsets use the target’s word size.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Offset {
    Bytes(i32),
    Words(i32),
}

/// Packed leaves are read little-endian with a stride of `bytes`.
pub(super) fn known_leaves(elements: &[u8], bytes: u8) -> impl Iterator<Item = u64> + '_ {
    elements.chunks(usize::from(bytes.max(1))).map(|leaf| {
        let mut word = [0; 8];
        word[..leaf.len()].copy_from_slice(leaf);
        u64::from_le_bytes(word)
    })
}

#[derive(Clone, Copy)]
pub(super) struct Comparison {
    pub relation: Relation,
    pub left: ValueId,
    pub right: ValueId,
}

impl Comparison {
    pub(super) const fn new(relation: Relation, left: ValueId, right: ValueId) -> Self {
        Self {
            relation,
            left,
            right,
        }
    }
}

/// An element range in the buffer IR. Its coordinates are independent of
/// how the source list value is carried across a call or stored in a field.
#[derive(Clone, Copy, Debug)]
pub struct BufferSlice {
    pub buffer: ValueId,
    pub start: ValueId,
    pub len: ValueId,
}

impl BufferSlice {
    #[must_use]
    pub const fn new(buffer: ValueId, start: ValueId, len: ValueId) -> Self {
        Self { buffer, start, len }
    }

    pub(super) const fn operands(self) -> [ValueId; 3] {
        [self.buffer, self.start, self.len]
    }

    pub(super) const fn read(operands: &[ValueId]) -> Self {
        Self::new(operands[0], operands[1], operands[2])
    }
}

/// The slice and element of a [push](Op::BufferPush) or [append](Op::BufferAppend).
#[derive(Clone, Copy, Debug)]
pub struct BufferInsertion<'a> {
    pub slice: BufferSlice,
    pub fields: &'a [ValueId],
}

impl<'a> BufferInsertion<'a> {
    /// # Panics
    ///
    /// If the operands do not name a complete slice.
    #[must_use]
    pub const fn read(operands: &'a [ValueId]) -> Self {
        let (slice, fields) = operands.split_at(3);
        Self {
            slice: BufferSlice::read(slice),
            fields,
        }
    }
}

/// The slice, index and new element of a [replacement](Op::BufferReplace).
#[derive(Clone, Copy, Debug)]
pub struct BufferReplacement<'a> {
    pub slice: BufferSlice,
    pub index: ValueId,
    pub fields: &'a [ValueId],
}

impl<'a> BufferReplacement<'a> {
    /// # Panics
    ///
    /// If the operands do not name a complete slice and an index.
    #[must_use]
    pub const fn read(operands: &'a [ValueId]) -> Self {
        let (prefix, fields) = operands.split_at(4);
        Self {
            slice: BufferSlice::read(prefix),
            index: prefix[3],
            fields,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BufferPosition {
    pub buffer: ValueId,
    pub start: ValueId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConcatFormat(u32);

impl ConcatFormat {
    pub(super) const MAX_PARTS: usize = 24;
    const SIGNED: u32 = 1 << Self::MAX_PARTS;
    const WIDTH_SHIFT: u32 = 25;

    pub(super) fn new(dynamic: u32, signed: bool, maximum: Option<NonZeroU64>) -> Self {
        assert!(dynamic < Self::SIGNED && (!signed || dynamic != 0));
        let width = maximum.map_or(127, |maximum| maximum.get().bit_width());
        Self((width << Self::WIDTH_SHIFT) | (u32::from(signed) * Self::SIGNED) | dynamic)
    }

    pub(super) const fn dynamic(self) -> u32 {
        self.0 & (Self::SIGNED - 1)
    }

    pub(super) const fn has_sign(self) -> bool {
        self.0 & Self::SIGNED != 0
    }

    /// Upper bound for a result shorter than 256 bytes.
    pub(super) fn short_limit(self) -> Option<u8> {
        let bits = self.0 >> Self::WIDTH_SHIFT;
        (bits <= u8::BITS).then(|| u8::MAX >> (u8::BITS - bits))
    }

    pub(super) fn needs_length_check(self, bits: u16) -> bool {
        self.0 >> Self::WIDTH_SHIFT > u32::from(bits)
    }
}

impl BufferPosition {
    #[must_use]
    pub const fn new(buffer: ValueId, start: ValueId) -> Self {
        Self { buffer, start }
    }
}

impl From<[ValueId; 2]> for BufferPosition {
    fn from([buffer, start]: [ValueId; 2]) -> Self {
        Self { buffer, start }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BufferMove {
    pub from: ValueId,
    pub count: ValueId,
    pub to: ValueId,
}

impl BufferMove {
    #[must_use]
    pub const fn new(from: ValueId, count: ValueId, to: ValueId) -> Self {
        Self { from, count, to }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// The result value supplies the class.
    Constant {
        value: u64,
    },
    /// The data pool stores an unsigned little-endian magnitude.
    NaturalConstant(DataId),
    AddressOf(DataId),
    /// Tags are local to the erased source type.
    Cell {
        tag: u32,
        fields: Range,
        shape: ShapeId,
    },
    CellTag {
        cell: ValueId,
    },
    /// The result value supplies the field class.
    CellField {
        cell: ValueId,
        index: u32,
        shape: ShapeId,
    },
    /// Sequences can share a buffer by referring to different runs.
    BufferEmpty {
        shape: ShapeId,
    },
    /// Objects stored in the image are immortal and immutable.
    Known(KnownId),
    /// Operands are the buffer, start, length, and added fields.
    /// Consumes claims to the buffer and fields.
    /// A unique buffer with room before the sequence can grow in place.
    BufferPush {
        operands: Range,
        shape: ShapeId,
    },
    /// Operands are the buffer, start, length, and added fields.
    /// Consumes claims to the buffer and fields.
    /// A unique buffer with room after the sequence can grow in place.
    BufferAppend {
        operands: Range,
        shape: ShapeId,
    },
    /// The replacement index follows the buffer, start, and length.
    /// Consumes claims to the buffer and fields and releases replaced fields.
    /// A shared buffer must be copied first.
    BufferReplace {
        operands: Range,
        shape: ShapeId,
    },
    /// Both ranges must fit, with the destination at or before the source.
    /// Pass source index, count, and destination after the sequence.
    /// Consumes the buffer claim and requires elements that own no claims.
    BufferMove {
        operands: Range,
        shape: ShapeId,
    },
    /// Operands describe the destination sequence before the source sequence.
    /// Consumes buffer claims and adds claims for copied source elements.
    /// A unique source prefix can reverse in place before its own suffix.
    BufferPrepend {
        operands: Range,
        shape: ShapeId,
    },
    /// Consumes claims to both buffers.
    /// A unique first buffer can be reused if it has room for the second.
    BufferExtend {
        operands: Range,
        shape: ShapeId,
    },
    /// Copies borrowed byte slices in order to a fresh buffer. At least one slice has a known nonzero length.
    /// A subsequent part may instead hold a word magnitude, zero, and its decimal length.
    BufferConcat {
        operands: Range,
        shape: ShapeId,
        /// These parts have a buffer owner, a start or magnitude, and a tagged length.
        format: ConcatFormat,
    },
    /// Operands are the buffer, start, length, and a count. Consumes the
    /// buffer claim and requires elements that own no claims. Returns a
    /// buffer nothing else holds, with room for `count` more elements after
    /// the sequence, and where the sequence starts in it.
    BufferReserve {
        operands: Range,
        shape: ShapeId,
    },
    /// The index of the first element pair of two sequences, each a buffer,
    /// a start and a length, whose bytes differ, or the shorter length where
    /// none do. Borrows both buffers.
    BufferDifference {
        operands: Range,
        shape: ShapeId,
    },
    /// A fresh buffer of `count` copies of one element of scalars: the
    /// count, then the element's fields. An element that is one natural may
    /// be given as [`Class::ZERO`]: zero is held as the zero word, which
    /// counts no claims.
    BufferRepeat {
        operands: Range,
        shape: ShapeId,
    },
    /// Reserves storage with no initialized elements.
    BufferRoom {
        count: ValueId,
        shape: ShapeId,
    },
    /// Borrow the buffer and keep it live across the call with [`Op::Keep`].
    BufferAt {
        buffer: ValueId,
        start: ValueId,
        shape: ShapeId,
    },
    /// Keeps a buffer live while an external routine uses its address.
    Keep {
        value: ValueId,
    },
    Claim {
        value: ValueId,
    },
    /// Releases storage when the last claim is dropped.
    Release {
        value: ValueId,
    },
    /// The result value supplies the leaf class.
    BufferField {
        buffer: ValueId,
        start: ValueId,
        index: u32,
        shape: ShapeId,
    },
    Binary {
        op: Binary,
        left: ValueId,
        right: ValueId,
    },
    Compare {
        relation: Relation,
        left: ValueId,
        right: ValueId,
    },
    Load {
        width: Width,
        address: ValueId,
        offset: Offset,
    },
    Store {
        width: Width,
        address: ValueId,
        offset: Offset,
        value: ValueId,
    },
    /// Requires a fixed distance and a machine-representable value.
    /// A left shift must fit its result unless [`Class::wraps`] applies.
    Shift {
        direction: Direction,
        value: ValueId,
        by: u16,
    },
    /// Only conversions change operand widths.
    Convert {
        value: ValueId,
    },
    Call {
        function: FunctionId,
        args: Range,
        at: At,
    },
    /// The address of `bytes` bytes of the frame of the function it is in:
    /// the same place each time it runs, until the function returns. Each
    /// run leaves what the slot holds undefined until it is written, so a
    /// pass may copy the operation.
    Frame {
        bytes: u32,
        align: super::Alignment,
    },
    /// `then` where `condition` is one and `otherwise` where it is zero,
    /// chosen without a branch. Both are of the result's class, a number, an
    /// address or a frame address, never an object, whose choice would need
    /// claims.
    Select {
        condition: ValueId,
        then: ValueId,
        otherwise: ValueId,
    },
    /// Native IEEE 754 operations may produce any NaN representation.
    Float {
        float: barb::float::Float,
        operands: Range,
    },
    /// Leading and trailing zero counts return the width for zero.
    /// Targets without the native operation run the function body.
    Count {
        count: barb::BitCount,
        value: ValueId,
    },
    /// The low `bits` of `value`, 16, 32 or 64, with their bytes in the opposite
    /// order.
    SwapBytes {
        bits: u16,
        value: ValueId,
    },
    /// The integer part, rounded toward zero, of the pattern `value` of
    /// `format`, whose magnitude is below 2^63 and so fits a signed word: at
    /// [`Class::Word`] that word, and at any other class of a pattern that
    /// is not negative.
    Truncate {
        format: barb::float::Format,
        value: ValueId,
    },
    If {
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
    },
    /// A run of bytes copied, filled, compared or searched; see
    /// [`super::block`].
    Block {
        block: super::block::Block,
        operands: Range,
    },
    /// Each `Continue` supplies the next iteration’s state.
    Loop {
        initial: Range,
        body: RegionId,
    },
}

/// Where an instruction names the values it reads, in order.
pub(super) enum Reads<'a> {
    Inline([Option<&'a mut ValueId>; 3]),
    /// A run of the program's operand pool.
    Run(&'a mut Range),
}

impl Op {
    /// The operands in evaluation order, even for commutative operations.
    pub(super) fn binary_inputs(self, expected: Binary) -> Option<[ValueId; 2]> {
        let (op, inputs) = self.binary()?;
        (op == expected).then_some(inputs)
    }

    pub(super) fn compared(self, expected: Relation) -> Option<[ValueId; 2]> {
        let (relation, inputs) = self.comparison()?;
        (relation == expected).then_some(inputs)
    }

    pub(super) const fn binary(self) -> Option<(Binary, [ValueId; 2])> {
        match self {
            Self::Binary { op, left, right } => Some((op, [left, right])),
            _ => None,
        }
    }

    pub(super) const fn comparison(self) -> Option<(Relation, [ValueId; 2])> {
        match self {
            Self::Compare {
                relation,
                left,
                right,
            } => Some((relation, [left, right])),
            _ => None,
        }
    }

    /// The condition and the regions taken for true and false, in that order.
    #[must_use]
    pub const fn branch(self) -> Option<(ValueId, [RegionId; 2])> {
        match self {
            Self::If {
                condition,
                then_region,
                else_region,
            } => Some((condition, [then_region, else_region])),
            _ => None,
        }
    }

    /// The regions held directly by this operation, then arm before else arm.
    pub fn regions(&self) -> impl Iterator<Item = RegionId> + use<> {
        let held = match *self {
            Self::If {
                then_region,
                else_region,
                ..
            } => [Some(then_region), Some(else_region)],
            Self::Loop { body, .. } => [Some(body), None],
            _ => [None, None],
        };
        held.into_iter().flatten()
    }

    /// The operands of an instruction whose first result is a buffer of the
    /// type its first operand is of.
    pub(super) const fn extends(&self) -> Option<Range> {
        match *self {
            Self::BufferPush { operands, .. }
            | Self::BufferAppend { operands, .. }
            | Self::BufferReplace { operands, .. }
            | Self::BufferMove { operands, .. }
            | Self::BufferPrepend { operands, .. }
            | Self::BufferExtend { operands, .. }
            | Self::BufferReserve { operands, .. }
            | Self::BufferConcat { operands, .. } => Some(operands),
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one line for each instruction, by how it holds what it reads"
    )]
    pub(super) const fn reads(&mut self) -> Reads<'_> {
        match self {
            Self::Constant { .. }
            | Self::NaturalConstant(_)
            | Self::AddressOf(_)
            | Self::Frame { .. }
            | Self::BufferEmpty { .. }
            | Self::Known(_) => Reads::Inline([None, None, None]),
            Self::CellTag { cell: value }
            | Self::CellField { cell: value, .. }
            | Self::BufferRoom { count: value, .. }
            | Self::Keep { value }
            | Self::Claim { value }
            | Self::Release { value }
            | Self::Load { address: value, .. }
            | Self::Convert { value }
            | Self::Shift { value, .. }
            | Self::Count { value, .. }
            | Self::SwapBytes { value, .. }
            | Self::Truncate { value, .. }
            | Self::If {
                condition: value, ..
            } => Reads::Inline([Some(value), None, None]),
            Self::Binary { left, right, .. }
            | Self::Compare { left, right, .. }
            | Self::BufferField {
                buffer: left,
                start: right,
                ..
            }
            | Self::BufferAt {
                buffer: left,
                start: right,
                ..
            }
            | Self::Store {
                address: left,
                value: right,
                ..
            } => Reads::Inline([Some(left), Some(right), None]),
            Self::Select {
                condition,
                then,
                otherwise,
            } => Reads::Inline([Some(condition), Some(then), Some(otherwise)]),
            Self::Cell { fields: run, .. }
            | Self::BufferPush { operands: run, .. }
            | Self::BufferAppend { operands: run, .. }
            | Self::BufferReplace { operands: run, .. }
            | Self::BufferMove { operands: run, .. }
            | Self::BufferPrepend { operands: run, .. }
            | Self::BufferExtend { operands: run, .. }
            | Self::BufferConcat { operands: run, .. }
            | Self::BufferReserve { operands: run, .. }
            | Self::BufferDifference { operands: run, .. }
            | Self::BufferRepeat { operands: run, .. }
            | Self::Call { args: run, .. }
            | Self::Block { operands: run, .. }
            | Self::Float { operands: run, .. }
            | Self::Loop { initial: run, .. } => Reads::Run(run),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Yield,
    Continue,
    Break,
    Return,
    /// Becomes the function: its values are the arguments, and what it
    /// returns is returned. Nothing of the caller runs after it, so its
    /// frame is gone by the time the function is entered.
    TailCall(FunctionId),
}

impl Exit {
    /// Whether it leaves the function.
    #[must_use]
    pub const fn is_leaving(self) -> bool {
        matches!(self, Self::Return | Self::TailCall(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terminator {
    pub exit: Exit,
    pub values: Range,
    /// Where source wrote the call it makes, if it makes one.
    pub at: At,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub params: Range,
    /// Contiguous storage lets passes scan instructions.
    pub ops: Range,
    /// A missing terminator requires instructions that cannot fall through.
    pub terminator: Option<Terminator>,
    pub termination: Termination,
}

/// What is known of the loop a region is the body of.
///
/// The ranges of its results hold only once it has ended, so one that nothing
/// reads is left out only where it [`Self::Ends`]: a pass that forgets to say
/// costs time, not meaning.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Termination {
    /// No pass said, or the region is no loop's body.
    #[default]
    Unsaid,
    Ends,
    MayHang,
}

/// Unit returns still transfer control back to the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returns<T> {
    Never,
    Values(T),
}

impl Returns<Range> {
    /// A nonreturning call has no result classes.
    #[must_use]
    pub const fn classes(self) -> Range {
        match self {
            Self::Never => Range::EMPTY,
            Self::Values(classes) => classes,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Declared(RegionId),
    Body(RegionId),
    /// The target checks the provider’s name and signature.
    External,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Parameter {
    pub name: Symbol,
    /// None until claims are placed.
    pub passing: Option<super::contract::Passing>,
    /// Which parameter of the definition source wrote it is, or is a part
    /// of, where places are recorded.
    pub written: Option<usize>,
}

/// Where source wrote a call, if anywhere. Each is equal to every other, so
/// that calls alike but for where they were written are alike.
#[derive(Clone, Copy, Debug, Default)]
pub struct At(pub Option<PlaceId>);

impl PartialEq for At {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for At {}

/// The line a debugger shows for an instruction, if any.
pub type Line = Option<SourceLine>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// Direct machine-IR clients have no Barb proof.
    pub tree_role: Option<barb::TreeRole>,
    /// Where source wrote it, which only a function lowered from Barb that
    /// recorded source locations has.
    pub written: Option<PlaceId>,
    /// Source aliases are resolved before the external declaration is created.
    pub name: Symbol,
    /// Parameters have values only in the root region of a body.
    pub params: Range,
    /// Parallel to `params` and used for diagnostics.
    pub(super) parameters: Range,
    pub returns: Returns<Range>,
    pub definition: Definition,
    pub contract: super::contract::Contract,
}

impl Function {
    #[must_use]
    pub const fn body(&self) -> Option<RegionId> {
        match self.definition {
            Definition::Body(body) => Some(body),
            Definition::Declared(_) | Definition::External => None,
        }
    }

    #[must_use]
    pub const fn external(&self) -> Option<Symbol> {
        match self.definition {
            Definition::Declared(_) | Definition::Body(_) => None,
            Definition::External => Some(self.name),
        }
    }
}

impl Class {
    /// Target word size supplies the width of word and address classes.
    ///
    /// # Panics
    /// If called for an arbitrary-precision natural.
    #[must_use]
    pub fn bits(self, word: u16) -> u16 {
        match self {
            Self::Bounded(facts) => facts
                .width()
                .expect("a number with no greatest has no fixed width"),
            Self::Cell(_) | Self::Buffer(_) | Self::Word | Self::Address | Self::Frame(_) => word,
            Self::Natural => panic!("an arbitrary-precision integer has no fixed width"),
        }
    }

    #[must_use]
    pub fn width(self) -> Option<u16> {
        match self {
            Self::Bounded(facts) => facts.width(),
            Self::Cell(_)
            | Self::Buffer(_)
            | Self::Natural
            | Self::Word
            | Self::Address
            | Self::Frame(_) => None,
        }
    }

    /// Wrapping at 64 bits avoids a wider natural intermediate.
    /// A machine register shift may reduce the distance modulo the word width.
    /// Bounds below the maximum width may no longer apply after wrapping.
    #[must_use]
    pub fn wraps(self) -> bool {
        matches!(self, Self::Bounded(_)) && self.width() == Some(64)
    }

    /// A narrower value can be read at a wider class without conversion,
    /// and a word of `word` holds a number no wider than itself.
    #[must_use]
    pub fn fits(self, expected: Self, word: WordWidth) -> bool {
        match (self, expected) {
            (Self::Cell(actual), Self::Cell(expected))
            | (Self::Buffer(actual), Self::Buffer(expected)) => actual == expected,
            // An own slot is lent only by a call: see `Slot`.
            (Self::Frame(actual), Self::Frame(expected)) => actual == expected,
            (Self::Address, Self::Address)
            | (Self::Word, Self::Word)
            | (Self::Natural, Self::Natural) => true,
            (Self::Bounded(facts), Self::Word) => {
                matches!(facts.width(), Some(bits) if bits <= word.bits)
            }
            // Equal storage widths can have different numeric ranges.
            (Self::Bounded(actual), Self::Bounded(expected)) => {
                match (actual.width(), expected.width()) {
                    (_, None) => true,
                    (None, Some(_)) => false,
                    (Some(actual), Some(expected)) => actual <= expected,
                }
            }
            _ => false,
        }
    }
}

impl Class {
    /// Whether converting a value of this class to `through` and then to
    /// `to` is converting it to `to`: the first conversion keeps every bit
    /// in a word of `width`, and the second is one this class may be given.
    #[must_use]
    pub fn converts_through(self, through: Self, to: Self, width: WordWidth) -> bool {
        let word = |class| matches!(class, Self::Word | Self::Address);
        let number = |class| matches!(class, Self::Word | Self::Bounded(_));
        let kept = (word(self) && word(through))
            || (number(self) && through == Self::Natural)
            || (number(self) && number(through) && self.fits(through, width));
        let allowed = self == to
            || (word(self) && word(to))
            || (number(self) && (number(to) || to == Self::Natural));
        kept && allowed
    }
}

/// The width of a target's word, which decides where arithmetic is evaluated.
///
/// A class is chosen before anything is split into words, and a bounded
/// number may be wider than a word. Evaluated at a word, a sum of one and a
/// word would lose what the word does not hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordWidth {
    bits: u16,
}

impl WordWidth {
    /// The narrowest word of any target, at which a program built for every
    /// target is read.
    pub const NARROWEST: Self = Self { bits: 16 };

    #[must_use]
    pub const fn new(bits: u16) -> Self {
        Self { bits }
    }

    #[must_use]
    pub const fn bits(self) -> u16 {
        self.bits
    }
}

/// Builders can specify constants outside their class’s range.
#[must_use]
pub(super) fn wrap(class: Class, value: u64) -> u64 {
    match class.width() {
        Some(bits) if bits < 64 => value & ((1 << bits) - 1),
        _ => value,
    }
}
