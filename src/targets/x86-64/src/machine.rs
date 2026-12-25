//! The allocated x86-64 instruction sequence between lowering and encoding.
//!
//! It is deliberately local to this target. Instructions name allocated
//! physical registers, while labels, frame slots, and data references remain
//! symbolic until encoding.

mod allocated;
mod assembler;

pub(crate) use allocated::{Allocated, Constants};
pub(crate) use assembler::Assembler;

use faun_machine::ir::DataId;
use faun_machine::targets::jumps::{Flow, Transfer};
pub(crate) use faun_regalloc::selection::Bitwise;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    /// Reserved for the process argument count.
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
    Xmm0 = 16,
    Xmm1 = 17,
    Xmm2 = 18,
    Xmm3 = 19,
    Xmm4 = 20,
    Xmm5 = 21,
    Xmm6 = 22,
    Xmm7 = 23,
    Xmm8 = 24,
    Xmm9 = 25,
    Xmm10 = 26,
    Xmm11 = 27,
    Xmm12 = 28,
    Xmm13 = 29,
    Xmm14 = 30,
    Xmm15 = 31,
}

impl From<Reg> for u8 {
    #[expect(clippy::as_conversions, reason = "reading a repr(u8) discriminant")]
    fn from(reg: Reg) -> Self {
        reg as Self
    }
}

impl Reg {
    pub(crate) fn index(self) -> usize {
        usize::from(u8::from(self))
    }

    pub(crate) const fn from_index(index: usize) -> Option<Self> {
        match index {
            0 => Some(Self::Rax),
            1 => Some(Self::Rcx),
            2 => Some(Self::Rdx),
            3 => Some(Self::Rbx),
            4 => Some(Self::Rsp),
            5 => Some(Self::Rbp),
            6 => Some(Self::Rsi),
            7 => Some(Self::Rdi),
            8 => Some(Self::R8),
            9 => Some(Self::R9),
            10 => Some(Self::R10),
            11 => Some(Self::R11),
            12 => Some(Self::R12),
            13 => Some(Self::R13),
            14 => Some(Self::R14),
            15 => Some(Self::R15),
            16 => Some(Self::Xmm0),
            17 => Some(Self::Xmm1),
            18 => Some(Self::Xmm2),
            19 => Some(Self::Xmm3),
            20 => Some(Self::Xmm4),
            21 => Some(Self::Xmm5),
            22 => Some(Self::Xmm6),
            23 => Some(Self::Xmm7),
            24 => Some(Self::Xmm8),
            25 => Some(Self::Xmm9),
            26 => Some(Self::Xmm10),
            27 => Some(Self::Xmm11),
            28 => Some(Self::Xmm12),
            29 => Some(Self::Xmm13),
            30 => Some(Self::Xmm14),
            31 => Some(Self::Xmm15),
            _ => None,
        }
    }

    pub(crate) fn is_xmm(self) -> bool {
        u8::from(self) >= 16
    }

    pub(crate) fn low(self) -> u8 {
        u8::from(self) & 7
    }

    pub(crate) fn is_extended(self) -> bool {
        u8::from(self) & 8 != 0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Alu {
    Add,
    Subtract,
    /// This is `adc`, which adds the carry flag and sets it again.
    AddCarry,
    /// This is `sbb`, which subtracts the carry flag and sets it again.
    SubtractBorrow,
    And,
    Or,
    Xor,
    Compare,
    Test,
}

impl Alu {
    const fn writes_plain_result(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Subtract | Self::And | Self::Or | Self::Xor
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Condition {
    Equal,
    NotEqual,
    Below,
    NotBelow,
    Sign,
    NotSign,
    Above,
    NotAbove,
}

impl Condition {
    pub(crate) const fn inverse(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::Below => Self::NotBelow,
            Self::NotBelow => Self::Below,
            Self::Sign => Self::NotSign,
            Self::NotSign => Self::Sign,
            Self::Above => Self::NotAbove,
            Self::NotAbove => Self::Above,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MemoryWidth {
    Byte,
    Bits16,
    Bits32,
    Word,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RegisterWidth {
    Low32,
    Word,
}

impl RegisterWidth {
    /// The narrower width that holds `bits`.
    pub(crate) const fn of(bits: u16) -> Self {
        if bits > 32 { Self::Word } else { Self::Low32 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShiftDirection {
    Left,
    Right,
}

/// `bsf` finds the lowest set bit, and `bsr` finds the highest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScanDirection {
    Forward,
    Reverse,
}

/// A string instruction repeated `rcx` times, from `rdi` up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StringMove {
    /// `rep movsb`, from `rsi` up.
    Copy,
    /// `rep stosb`, of `al`.
    Fill,
}

/// The address is `base + index * 2^scale`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct IndexedAddress {
    pub(crate) base: Reg,
    pub(crate) index: Reg,
    pub(crate) scale: u8,
}

/// The address is `base`, plus `index * 2^scale` when there is an index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Address {
    pub(crate) base: Reg,
    pub(crate) index: Option<Reg>,
    pub(crate) scale: u8,
}

impl Address {
    /// The displacement that reaches from this address what `displacement`
    /// reached before each register in `added` had its constant added.
    fn before(self, added: &[(Reg, i32)], displacement: i32) -> Option<i32> {
        added
            .iter()
            .try_fold(displacement, |displacement, &(reg, by)| {
                let based = if reg == self.base { by } else { 0 };
                let indexed = if Some(reg) == self.index {
                    by.checked_mul(1 << self.scale)?
                } else {
                    0
                };
                displacement.checked_sub(based)?.checked_sub(indexed)
            })
    }

    /// `rsp` cannot be an index register.
    fn has_valid_banks(self) -> bool {
        !self.base.is_xmm()
            && self
                .index
                .is_none_or(|index| !index.is_xmm() && index != Reg::Rsp)
    }
}

/// What an instruction reads from memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Memory {
    At(Address, i32),
    Frame(FrameSlot),
}

/// What a number in memory is compared with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Against {
    /// A register on the left, with memory on the right.
    Left(Reg),
    /// A register on the right, with memory on the left.
    Right(Reg),
    /// An immediate on the right.
    Immediate(i32),
}

pub(crate) use faun_machine::targets::code::Label;

/// A slot is eight bytes, and its byte offset is assigned only when the
/// instruction is encoded.
pub(crate) use faun_regalloc::FrameSlot;

pub(crate) trait SlotOffset {
    fn checked_offset(self) -> Option<u32>;

    fn offset(self) -> u32
    where
        Self: Sized,
    {
        self.checked_offset().expect("a verified x86 frame slot")
    }
}

impl SlotOffset for FrameSlot {
    fn checked_offset(self) -> Option<u32> {
        self.number().checked_mul(8)
    }
}

impl faun_regalloc::Register for Reg {
    fn number(self) -> u8 {
        u8::from(self)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Packed {
    Positive(barb::float::Format),
    Expand(faun_machine::ir::byte_lanes::Pairing, IndexedAddress, i32),
    EvenFloats(barb::float::Format, IndexedAddress, i32),
    LoadFloats(IndexedAddress, i32),
    FloatMemory(barb::float::Float, IndexedAddress, i32),
    StoreFloats(IndexedAddress, i32),
    Broadcast(barb::float::Format),
    Float(barb::float::Float, Reg),
    LoadWide(IndexedAddress, i32),
    StoreWide(IndexedAddress, i32),
    ShiftWide(faun_machine::ir::Direction, u8),
    Zero,
    Extend,
    /// An operation on lanes of 16 bits, over sixteen lanes where wide and
    /// otherwise eight.
    Words {
        op: Words,
        wide: bool,
    },
    /// The low 16 bits of a word in each lane.
    BroadcastWords {
        wide: bool,
    },
    Shift(faun_machine::ir::Direction, u8),
    Pack,
    /// A 256-bit operation of the lanes of the register named and the
    /// source's, whichever way it divides them.
    Joined(Joined, Reg),
    /// The source with each of its lanes of this many bits shifted.
    ShiftLanes {
        direction: faun_machine::ir::Direction,
        bits: LaneBits,
        by: u8,
    },
    /// The upper 128 bits of the source, and nothing above them.
    UpperHalf,
    /// The low 128 bits of the source with their two halves exchanged.
    SwapWords,
}

/// What two vectors of 256 bits are joined into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Joined {
    /// Sums of lanes of 32 bits.
    Add32,
    /// Sums of lanes of 64 bits.
    Add64,
    /// Products of signed lanes of 16 bits, added to their neighbours' in
    /// lanes of 32.
    PairProducts,
    /// The least of lanes of 16 bits, unsigned.
    Least,
    /// The most of lanes of 16 bits, unsigned.
    Most,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LaneBits {
    ThirtyTwo,
    SixtyFour,
}

/// What each lane of 16 bits becomes, of itself and the source's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Words {
    Copy,
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    /// All ones where it is more, as signed numbers, and otherwise zero.
    More,
}

/// How two floats are compared for a mask. A NaN is above nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FloatTest {
    Above,
    NotAbove,
}

impl FloatTest {
    pub(crate) const fn inverse(self) -> Self {
        match self {
            Self::Above => Self::NotAbove,
            Self::NotAbove => Self::Above,
        }
    }
}

/// How many bytes a vector of bytes holds: 16 in an `xmm` register with
/// SSE2's encodings, which every level has, or 32 in a `ymm` register with
/// AVX2's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lanes {
    Sixteen,
    ThirtyTwo,
}

impl Lanes {
    pub(crate) const fn bytes(self) -> i32 {
        match self {
            Self::Sixteen => 16,
            Self::ThirtyTwo => 32,
        }
    }
}

/// An instruction on a vector of bytes. SSE2's forms overwrite their left
/// operand, so at sixteen lanes `dst` must be `left`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteVector {
    /// Every byte the low byte of the general register `src`.
    Broadcast {
        dst: Reg,
        src: Reg,
    },
    /// The bytes at `base`, which is a multiple of the vector's width
    /// where `aligned` says so.
    Load {
        dst: Reg,
        base: Reg,
        aligned: bool,
    },
    /// Writes `src` at `base`, which need not be aligned.
    Store {
        src: Reg,
        base: Reg,
    },
    Copy {
        dst: Reg,
        src: Reg,
    },
    /// Each byte all ones where `left` and `right` are equal, else zero.
    Equal {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// Each byte the larger of `left`'s and `right`'s, unsigned.
    Max {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// Each byte the smaller of `left`'s and `right`'s, unsigned.
    Min {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    Or {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// The high bit of each byte of `src`, the first lowest, into the
    /// general register `dst`.
    MoveMask {
        dst: Reg,
        src: Reg,
    },
    /// `vzeroupper`, which a routine that wrote a `ymm` register runs
    /// before it leaves, so that SSE code after it does not wait on the
    /// upper halves.
    ZeroUpper,
}

impl ByteVector {
    fn has_valid_banks(self, lanes: Lanes) -> bool {
        match self {
            Self::Broadcast { dst, src } => dst.is_xmm() && !src.is_xmm(),
            Self::Load {
                dst: vector, base, ..
            }
            | Self::Store { src: vector, base } => vector.is_xmm() && !base.is_xmm(),
            Self::Copy { dst, src } => dst.is_xmm() && src.is_xmm(),
            Self::Equal { dst, left, right }
            | Self::Max { dst, left, right }
            | Self::Min { dst, left, right }
            | Self::Or { dst, left, right } => {
                dst.is_xmm()
                    && left.is_xmm()
                    && right.is_xmm()
                    && (lanes == Lanes::ThirtyTwo || dst == left)
            }
            Self::MoveMask { dst, src } => !dst.is_xmm() && src.is_xmm(),
            Self::ZeroUpper => lanes == Lanes::ThirtyTwo,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inst {
    Packed {
        op: Packed,
        dst: Reg,
        src: Reg,
    },
    Bytes {
        op: ByteVector,
        lanes: Lanes,
    },
    XorSelf {
        dst: Reg,
    },
    Move {
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// This is `xchg` at word width, and it leaves the flags unchanged.
    Exchange {
        left: Reg,
        right: Reg,
    },
    PushImmediate(i8),
    PushRegister {
        src: Reg,
    },
    Pop {
        dst: Reg,
    },
    MoveImmediate32 {
        dst: Reg,
        value: u32,
    },
    MoveSignExtendedImmediate32 {
        dst: Reg,
        value: i32,
    },
    MoveImmediate64 {
        dst: Reg,
        value: u64,
    },
    Load {
        width: MemoryWidth,
        dst: Reg,
        base: Reg,
        displacement: i32,
    },
    /// A comparison of a number of `width` in memory with another.
    CompareMemory {
        width: MemoryWidth,
        memory: Memory,
        against: Against,
    },
    LoadIndexed {
        width: MemoryWidth,
        dst: Reg,
        base: Reg,
        index: Reg,
        /// The index is shifted left by this amount, from zero to three.
        scale: u8,
        displacement: i32,
    },
    Store {
        width: MemoryWidth,
        src: Reg,
        base: Reg,
        displacement: i32,
    },
    StoreIndexed {
        width: MemoryWidth,
        src: Reg,
        base: Reg,
        index: Reg,
        scale: u8,
        displacement: i32,
    },
    /// The immediate is sign-extended to a word when a word is stored.
    StoreImmediate {
        width: MemoryWidth,
        base: Reg,
        index: Option<Reg>,
        scale: u8,
        displacement: i32,
        immediate: i32,
    },
    Narrow {
        dst: Reg,
        bits: u16,
    },
    /// Sets the flags as `Narrow` to at most seven bits would, writing no
    /// register.
    TestLowBits {
        src: Reg,
        bits: u16,
    },
    Shift {
        direction: ShiftDirection,
        dst: Reg,
        by: u8,
        bits: u16,
    },
    /// The shift count is in `cl`, and the shift is at word width.
    ShiftByCount {
        direction: ShiftDirection,
        dst: Reg,
    },
    /// BMI2's `shlx` or `shrx`, at word width, which leaves the flags as
    /// they were.
    ShiftAnywhere {
        direction: ShiftDirection,
        dst: Reg,
        src: Reg,
        count: Reg,
    },
    /// The count is the immediate, or CL when there is none, and for byte
    /// and halfword rotates the input is already zero-extended to the full
    /// register.
    RotateLeft {
        dst: Reg,
        src: Reg,
        bits: u16,
        by: Option<u8>,
    },
    /// When `src` is zero, the zero flag is set and `dst` is undefined, so the
    /// code that follows tests the flag before it reads `dst`.
    BitScan {
        direction: ScanDirection,
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// `popcnt` is past the baseline, so it is emitted only from
    /// [`crate::features::Level::V2`].
    PopCount {
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// `bswap`, which has no form with a source of its own.
    SwapBytes {
        dst: Reg,
        width: RegisterWidth,
    },
    /// Signed and unsigned multiplication agree on the low word, and no
    /// instruction reads the high half.
    Multiply {
        dst: Reg,
        src: Reg,
    },
    MultiplyImmediate {
        dst: Reg,
        src: Reg,
        immediate: i32,
        bits: u16,
    },
    /// The multiplier is three, five or nine, and the flags are left
    /// unchanged because the result is computed as an address that is never
    /// read.
    Scale {
        dst: Reg,
        src: Reg,
        times: u8,
        plus: i32,
        bits: u16,
    },
    /// The sum is computed as an address that is never read, so the flags are
    /// left unchanged and neither operand needs to be `dst`.
    Add3 {
        dst: Reg,
        base: Reg,
        index: Option<Reg>,
        plus: i32,
        width: RegisterWidth,
    },
    /// `Add3` with an index that is scaled.
    ScaledAdd {
        dst: Reg,
        address: IndexedAddress,
        plus: i32,
        width: RegisterWidth,
    },
    /// This divides `rdx` and `rax` by `divisor`, with the quotient in `rax`
    /// and the remainder in `rdx`.
    Divide {
        divisor: Reg,
        width: RegisterWidth,
    },
    /// This is `inc`, which sets every flag but the carry, so a loop can count
    /// without losing the carry between its digits.
    Increment {
        dst: Reg,
    },
    /// This multiplies `rax` by `rcx` and puts the high word in `rdx` and the
    /// low word in `rax`.
    MultiplyWide,
    /// BMI2's `mulx` with both destinations `dst`, which then holds the high
    /// word of the product of `rdx` and `src`.
    HighProduct {
        dst: Reg,
        src: Reg,
    },
    FloatCompare {
        left: Reg,
        right: Reg,
        bits: u16,
    },
    /// Binary operations before V3 tie their result to the left input, sqrt has
    /// independent operands, and a fused multiply-add adds the product of
    /// `left` and `right` to `dst`.
    Float {
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        right: Option<Reg>,
    },
    /// `cvttss2si` or `cvttsd2si` into a whole register: the integer part
    /// of the float in `src`, rounded toward zero.
    Truncate {
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    /// `cvtsi2ss` or `cvtsi2sd` from a whole register, into the low lane of
    /// `dst`.
    FloatOfWhole {
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    /// `andps`, `orps` or `xorps`, which give the bits the integer operation
    /// would across the whole vector register.
    FloatBits {
        op: Bitwise,
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// `vcmpss` or `vcmpsd`: all ones in `dst` where the floats compare so,
    /// else zero.
    FloatMask {
        test: FloatTest,
        dst: Reg,
        left: Reg,
        right: Reg,
        bits: u16,
    },
    /// `vblendvps` or `vblendvpd`: `then` where `mask` is ones, else
    /// `otherwise`.
    FloatBlend {
        dst: Reg,
        mask: Reg,
        then: Reg,
        otherwise: Reg,
        bits: u16,
    },
    /// The number from the program's constants, zero-extended to the whole
    /// vector register: `movss` where it fits 32 bits, else `movsd`.
    LoadConstant {
        dst: Reg,
        value: u64,
    },
    /// A binary operation of `left` with a number from the program's
    /// constants, read where it is.
    FloatWithConstant {
        left: Reg,
        float: barb::float::Float,
        dst: Reg,
        value: u64,
    },
    /// [`Self::FloatCompare`] of `left` with a number from the program's
    /// constants.
    FloatCompareConstant {
        left: Reg,
        value: u64,
        bits: u16,
    },
    /// [`Self::Float`] with its last operand read from memory, as wide as
    /// the format. A square root reads nothing else, and its `left` is
    /// `dst`.
    FloatLoad {
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        address: Address,
        displacement: i32,
    },
    /// [`Self::FloatCompare`] of `left` with a number read from memory.
    FloatCompareLoad {
        left: Reg,
        address: Address,
        displacement: i32,
        bits: u16,
    },
    Syscall,
    /// A word of the thread's own block, which `fs` points at, into `dst`.
    LoadThread {
        dst: Reg,
        displacement: i32,
    },
    /// The word at `base`, which another thread may write, into `dst`. It is
    /// not a `Load`, since folding one into a later reader would read this
    /// word after the words loaded in between.
    LoadShared {
        dst: Reg,
        base: Reg,
    },
    /// Exchanges `with` and the word at `base`, as one step no other thread
    /// sees half of, and which every other access keeps its side of.
    ExchangeMemory {
        base: Reg,
        with: Reg,
    },
    /// Leaf `eax` of the processor's identification, into `eax`, `ebx`,
    /// `ecx` and `edx`.
    Cpuid,
    /// The extended control register `ecx`, into `edx:eax`.
    Xgetbv,
    RepeatString(StringMove),
    /// A user program may not run `hlt`, so the processor faults and the
    /// kernel ends the program with `SIGSEGV`.
    Halt,
    LoadFrame {
        dst: Reg,
        slot: FrameSlot,
    },
    StoreFrame {
        src: Reg,
        slot: FrameSlot,
    },
    OpenFrame {
        slots: u32,
    },
    CloseFrame {
        slots: u32,
    },
    Alu {
        op: Alu,
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    AluImmediate {
        op: Alu,
        dst: Reg,
        immediate: i32,
        bits: u16,
    },
    SetIf {
        condition: Condition,
        dst: Reg,
    },
    /// `cmov`: `src` into `dst` where `condition` holds.
    MoveIf {
        condition: Condition,
        dst: Reg,
        src: Reg,
    },
    LoadDataAddress {
        dst: Reg,
        data: DataId,
    },
    Call {
        target: Label,
    },
    /// The target is code the program did not write, and it follows the C
    /// calling convention.
    CallRegister {
        target: Reg,
    },
    Return,
    Jump {
        condition: Option<Condition>,
        target: Label,
    },
}

impl Inst {
    /// Whether this is known to leave the flags and `reg` as they were.
    fn keeps(self, reg: Reg) -> bool {
        match self {
            Self::Store { .. }
            | Self::StoreIndexed { .. }
            | Self::StoreImmediate { .. }
            | Self::StoreFrame { .. } => true,
            Self::Move { dst, .. }
            | Self::Load { dst, .. }
            | Self::LoadIndexed { dst, .. }
            | Self::LoadFrame { dst, .. }
            | Self::Scale { dst, .. }
            | Self::Add3 { dst, .. }
            | Self::ScaledAdd { dst, .. }
            | Self::ShiftAnywhere { dst, .. }
            | Self::MoveIf { dst, .. }
            | Self::LoadConstant { dst, .. }
            | Self::Float { dst, .. }
            | Self::FloatLoad { dst, .. }
            | Self::FloatWithConstant { dst, .. }
            | Self::FloatBits { dst, .. }
            | Self::FloatMask { dst, .. }
            | Self::FloatBlend { dst, .. }
            | Self::Truncate { dst, .. } => dst != reg,
            _ => false,
        }
    }

    /// Without this check, a wrong-bank operand would silently encode as an
    /// unrelated physical register with the same instruction bit fields.
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive bank contract for the physical instruction vocabulary"
    )]
    fn has_valid_banks(self) -> bool {
        match self {
            Self::Bytes { op, lanes } => op.has_valid_banks(lanes),
            Self::Exchange { left, right } => !left.is_xmm() && !right.is_xmm() && left != right,
            Self::Packed {
                op:
                    Packed::LoadWide(a, _)
                    | Packed::StoreWide(a, _)
                    | Packed::FloatMemory(_, a, _)
                    | Packed::Expand(_, a, _)
                    | Packed::EvenFloats(_, a, _)
                    | Packed::LoadFloats(a, _)
                    | Packed::StoreFloats(a, _),
                dst,
                src,
            } => {
                dst.is_xmm()
                    && src.is_xmm()
                    && !a.base.is_xmm()
                    && !a.index.is_xmm()
                    && a.index != Reg::Rsp
            }
            Self::Packed {
                op: Packed::BroadcastWords { .. },
                dst,
                src,
            } => dst.is_xmm() && !src.is_xmm(),
            Self::Packed {
                op: Packed::Broadcast(_),
                dst,
                ..
            }
            | Self::LoadConstant { dst, .. } => dst.is_xmm(),
            Self::Packed {
                op: Packed::Float(_, left) | Packed::Joined(_, left),
                dst,
                src,
            } => left.is_xmm() && dst.is_xmm() && src.is_xmm(),
            Self::Packed { dst, src, .. } => dst.is_xmm() && src.is_xmm(),
            Self::FloatBits {
                dst, left, right, ..
            }
            | Self::FloatMask {
                dst, left, right, ..
            } => dst.is_xmm() && left.is_xmm() && right.is_xmm(),
            Self::FloatBlend {
                dst,
                mask,
                then,
                otherwise,
                ..
            } => dst.is_xmm() && mask.is_xmm() && then.is_xmm() && otherwise.is_xmm(),
            Self::FloatWithConstant { dst, left, .. } => dst.is_xmm() && left.is_xmm(),
            Self::FloatCompareConstant { left, bits, .. } => {
                left.is_xmm() && matches!(bits, 32 | 64)
            }
            Self::FloatCompare { left, right, bits } => {
                left.is_xmm() && right.is_xmm() && matches!(bits, 32 | 64)
            }
            Self::FloatLoad {
                float,
                dst,
                left,
                address,
                ..
            } => {
                use barb::float::Operation;
                dst.is_xmm()
                    && left.is_xmm()
                    && address.has_valid_banks()
                    && match float.operation {
                        Operation::Add | Operation::Sub | Operation::Mul | Operation::Div => true,
                        Operation::Sqrt => left == dst,
                        _ => false,
                    }
            }
            Self::FloatCompareLoad {
                left,
                address,
                bits,
                ..
            } => left.is_xmm() && address.has_valid_banks() && matches!(bits, 32 | 64),
            Self::Truncate { dst, src, bits } => {
                !dst.is_xmm() && src.is_xmm() && matches!(bits, 32 | 64)
            }
            Self::FloatOfWhole { dst, src, bits } => {
                dst.is_xmm() && !src.is_xmm() && matches!(bits, 32 | 64)
            }
            Self::Float {
                float,
                dst,
                left,
                right,
            } => {
                dst.is_xmm()
                    && left.is_xmm()
                    && right.is_none_or(Reg::is_xmm)
                    && (float.operation.arity() >= 2) == right.is_some()
            }
            Self::Load {
                width, dst, base, ..
            } => {
                !base.is_xmm()
                    && (!dst.is_xmm() || matches!(width, MemoryWidth::Bits32 | MemoryWidth::Word))
            }
            Self::CompareMemory {
                memory, against, ..
            } => {
                (match memory {
                    Memory::At(address, _) => address.has_valid_banks(),
                    Memory::Frame(_) => true,
                }) && match against {
                    Against::Left(reg) | Against::Right(reg) => !reg.is_xmm(),
                    Against::Immediate(_) => true,
                }
            }
            // `rsp` cannot be an index register.
            Self::LoadIndexed {
                width,
                dst,
                base,
                index,
                ..
            } => {
                !base.is_xmm()
                    && !index.is_xmm()
                    && index != Reg::Rsp
                    && (!dst.is_xmm() || matches!(width, MemoryWidth::Bits32 | MemoryWidth::Word))
            }
            Self::Store {
                width, src, base, ..
            } => {
                !base.is_xmm()
                    && (!src.is_xmm() || matches!(width, MemoryWidth::Bits32 | MemoryWidth::Word))
            }
            Self::StoreIndexed {
                width,
                src,
                base,
                index,
                ..
            } => {
                !base.is_xmm()
                    && !index.is_xmm()
                    && index != Reg::Rsp
                    && (!src.is_xmm() || matches!(width, MemoryWidth::Bits32 | MemoryWidth::Word))
            }
            Self::StoreImmediate { base, index, .. } => {
                !base.is_xmm() && index.is_none_or(|index| !index.is_xmm() && index != Reg::Rsp)
            }
            Self::XorSelf { dst }
            | Self::Pop { dst }
            | Self::Increment { dst }
            | Self::MoveImmediate32 { dst, .. }
            | Self::MoveSignExtendedImmediate32 { dst, .. }
            | Self::MoveImmediate64 { dst, .. }
            | Self::Narrow { dst, .. }
            | Self::Shift { dst, .. }
            | Self::ShiftByCount { dst, .. }
            | Self::AluImmediate { dst, .. }
            | Self::SetIf { dst, .. }
            | Self::LoadThread { dst, .. }
            | Self::LoadShared { dst, .. }
            | Self::SwapBytes { dst, .. }
            | Self::LoadDataAddress { dst, .. } => !dst.is_xmm(),
            Self::PushRegister { src }
            | Self::Divide { divisor: src, .. }
            | Self::TestLowBits { src, .. }
            | Self::CallRegister { target: src } => !src.is_xmm(),
            Self::Multiply { dst, src }
            | Self::HighProduct { dst, src }
            | Self::RotateLeft { dst, src, .. }
            | Self::BitScan { dst, src, .. }
            | Self::PopCount { dst, src, .. }
            | Self::MultiplyImmediate { dst, src, .. }
            | Self::MoveIf { dst, src, .. }
            | Self::Alu { dst, src, .. } => !dst.is_xmm() && !src.is_xmm(),
            Self::ShiftAnywhere {
                dst, src, count, ..
            } => !dst.is_xmm() && !src.is_xmm() && !count.is_xmm(),
            // `rsp` cannot be a scaled index register.
            Self::Scale { dst, src, .. } => !dst.is_xmm() && !src.is_xmm() && src != Reg::Rsp,
            Self::ScaledAdd {
                dst,
                address: IndexedAddress { base, index, scale },
                ..
            } => {
                !dst.is_xmm()
                    && !base.is_xmm()
                    && !index.is_xmm()
                    && index != Reg::Rsp
                    && (1..=3).contains(&scale)
            }
            Self::Add3 {
                dst, base, index, ..
            } => {
                !dst.is_xmm()
                    && !base.is_xmm()
                    && index.is_none_or(|index| !index.is_xmm() && index != Reg::Rsp)
            }
            Self::Move { .. }
            | Self::LoadFrame { .. }
            | Self::StoreFrame { .. }
            | Self::OpenFrame { .. }
            | Self::CloseFrame { .. }
            | Self::PushImmediate(_)
            | Self::MultiplyWide
            | Self::Syscall
            | Self::ExchangeMemory { .. }
            | Self::Cpuid
            | Self::Xgetbv
            | Self::RepeatString(_)
            | Self::Halt
            | Self::Call { .. }
            | Self::Return
            | Self::Jump { .. } => true,
        }
    }
}

impl Transfer for Inst {
    fn flow(&self) -> Flow {
        match *self {
            Self::Jump {
                condition: None,
                target,
            } => Flow::Jump(target),
            Self::Jump {
                condition: Some(_),
                target,
            } => Flow::Branch(target),
            Self::Call { target } => Flow::Names(target),
            Self::Return => Flow::Leaves,
            _ => Flow::Next,
        }
    }

    fn retarget(&mut self, label: Label) {
        if let Self::Jump { target, .. } = self {
            *target = label;
        }
    }

    fn invert(&mut self) {
        if let Self::Jump {
            condition: Some(condition),
            ..
        } = self
        {
            *condition = condition.inverse();
        }
    }
}

/// How a register is narrowed to its low bits. The encoder writes what this
/// says and a branch asks it whether the flags were set, so the two agree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Narrowing {
    Clear,
    ZeroExtendByte,
    ZeroExtend16,
    MoveLow32,
    Nothing,
    And(u32),
    Shifts(u8),
}

impl Narrowing {
    /// # Panics
    /// If `bits` is wider than a register, which verification refuses.
    pub(crate) fn of(bits: u16) -> Self {
        match bits {
            0 => Self::Clear,
            8 => Self::ZeroExtendByte,
            16 => Self::ZeroExtend16,
            32 => Self::MoveLow32,
            64 => Self::Nothing,
            1..=31 => Self::And((1 << bits) - 1),
            33..=63 => Self::Shifts(u8::try_from(64 - bits).expect("a register shift")),
            other => panic!("no {other}-bit form on this target"),
        }
    }

    /// Whether the flags then say `NotEqual` where what is left is not zero.
    /// A zero extension and a move leave the flags as they were.
    pub(crate) const fn sets_flags(self) -> bool {
        matches!(self, Self::And(_))
    }
}
