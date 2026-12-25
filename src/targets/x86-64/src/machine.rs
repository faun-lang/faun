//! The allocated x86-64 instruction sequence between lowering and encoding.
//!
//! It is deliberately local to this target. Instructions name allocated
//! physical registers, while labels, frame slots, and data references remain
//! symbolic until encoding.

use faun_machine::ir::{DataId, FunctionId, Line, Program};
use faun_machine::targets::code::Code;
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

#[derive(Debug)]
pub(crate) struct Allocated {
    /// Every label is bound, which the builder checks when it finishes.
    code: Code<Inst>,
    /// The functions are in layout order.
    functions: Vec<(FunctionId, Label)>,
    /// Where each number a [`Inst::LoadConstant`] reads is in the program's
    /// data, once [`Self::place_constants`] has put them there.
    constants: Constants,
}

/// The numbers the code loads, each once in the program's data for each
/// width it is read at.
#[derive(Debug, Default)]
pub(crate) struct Constants {
    placed: rustc_hash::FxHashMap<Constant, DataId>,
}

/// A number and how many bytes of it an instruction reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Constant {
    pub(crate) value: u64,
    pub(crate) bytes: usize,
}

impl Inst {
    /// The constant it reads from the program's data, if any.
    pub(crate) fn constant(&self) -> Option<Constant> {
        match *self {
            Self::LoadConstant { value, .. } => Some(Constant {
                value,
                bytes: if value <= 0xFFFF_FFFF { 4 } else { 8 },
            }),
            Self::FloatWithConstant { float, value, .. } => Some(Constant {
                value,
                bytes: usize::from(float.format.bits() / 8),
            }),
            Self::FloatCompareConstant { value, bits, .. } => Some(Constant {
                value,
                bytes: usize::from(bits / 8),
            }),
            _ => None,
        }
    }
}

impl Constants {
    /// Where the data must start: on a word where it holds constants.
    pub(crate) fn alignment(&self) -> usize {
        if self.placed.is_empty() { 1 } else { 8 }
    }

    /// # Panics
    /// If the number was not placed, which encoding before
    /// [`Allocated::place_constants`] would be.
    pub(crate) fn data(&self, constant: Constant) -> DataId {
        *self
            .placed
            .get(&constant)
            .unwrap_or_else(|| panic!("{constant:?} is placed before encoding"))
    }
}

impl Allocated {
    /// Returns each function and its first instruction, in layout order.
    pub(crate) fn functions(&self) -> impl Iterator<Item = (FunctionId, usize)> + '_ {
        self.functions
            .iter()
            .map(|&(function, label)| (function, self.label_position(label)))
    }

    pub(crate) fn instructions(&self) -> &[Inst] {
        self.code.insts()
    }

    /// Where source wrote each instruction.
    pub(crate) fn lines(&self) -> &[Line] {
        self.code.lines()
    }

    /// Adds the numbers the code loads to the program's data, once each:
    /// the 8-byte ones, then the 4-byte ones, the first on a word, so that
    /// none crosses a cache line. A program that loads none keeps its data
    /// as it was.
    pub(crate) fn place_constants(&mut self, program: &mut Program) {
        let mut constants: Vec<Constant> = Vec::new();
        for constant in self.code.insts().iter().filter_map(Inst::constant) {
            if !constants.contains(&constant) {
                constants.push(constant);
            }
        }
        if constants.is_empty() {
            return;
        }
        constants.sort_by_key(|constant| core::cmp::Reverse(constant.bytes));
        let padding = program.data().len().next_multiple_of(8) - program.data().len();
        if padding > 0 {
            program.intern(&[0; 8][..padding]);
        }
        for constant in constants {
            let bytes = constant.value.to_le_bytes();
            let data = program.intern(&bytes[..constant.bytes]);
            self.constants.placed.insert(constant, data);
        }
    }

    pub(crate) const fn constants(&self) -> &Constants {
        &self.constants
    }

    /// # Panics
    /// Never: finishing checked that every label is bound.
    pub(crate) fn label_position(&self, label: Label) -> usize {
        self.code
            .position(label)
            .expect("finishing checked every label is bound")
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one local validity check per allocated instruction family"
    )]
    fn verify(&self) -> Result<(), String> {
        for (at, inst) in self.instructions().iter().enumerate() {
            if !inst.has_valid_banks() {
                return Err(format!("x86 instruction {at} has invalid register banks"));
            }
            match *inst {
                Inst::Call { target } | Inst::Jump { target, .. }
                    if target.index() >= self.code.labels().len() =>
                {
                    return Err(format!("x86 instruction {at} refers to an unknown label"));
                }
                Inst::Narrow { bits, .. }
                | Inst::Alu { bits, .. }
                | Inst::AluImmediate { bits, .. }
                    if bits > 64 =>
                {
                    return Err(format!("x86 instruction {at} has unsupported width {bits}"));
                }
                Inst::Shift { bits, .. } if bits == 0 || bits > 64 => {
                    return Err(format!("x86 instruction {at} has unsupported width {bits}"));
                }
                Inst::RotateLeft { bits, .. } if !matches!(bits, 8 | 16 | 32 | 64) => {
                    return Err(format!("x86 rotate has unsupported width {bits}"));
                }
                Inst::RotateLeft { dst, src, bits, by }
                    if dst != src && (by.is_none() || bits < 32) =>
                {
                    return Err(format!(
                        "x86 rotate at {at} needs its input in the destination"
                    ));
                }
                Inst::OpenFrame { slots } | Inst::CloseFrame { slots } if slots == 0 => {
                    return Err(format!(
                        "x86 instruction {at} has an empty frame adjustment"
                    ));
                }
                Inst::OpenFrame { slots } | Inst::CloseFrame { slots }
                    if slots.checked_mul(8).is_none() =>
                {
                    return Err(format!("x86 instruction {at} has a frame over 4 GiB"));
                }
                Inst::LoadFrame { slot, .. }
                | Inst::StoreFrame { slot, .. }
                | Inst::CompareMemory {
                    memory: Memory::Frame(slot),
                    ..
                } if slot.checked_offset().is_none() => {
                    return Err(format!(
                        "x86 instruction {at} refers past the 4 GiB frame limit"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }
}

#[derive(Debug, Default)]
pub(crate) struct Assembler {
    code: Code<Inst>,
    functions: Vec<(FunctionId, Label)>,
}

impl Assembler {
    pub(crate) fn label(&mut self) -> Label {
        self.code.label()
    }

    /// # Panics
    ///
    /// If the label is already bound, or was made by another builder.
    pub(crate) fn bind(&mut self, label: Label) {
        self.code.bind(label);
    }

    pub(crate) fn starts(&mut self, function: FunctionId, label: Label) {
        self.functions.push((function, label));
    }

    /// # Errors
    /// Reports an unbound label or an instruction x86-64 does not have.
    pub(crate) fn finish(self) -> Result<Allocated, String> {
        if let Some((label, _)) = self.code.labels().find(|(_, position)| position.is_none()) {
            return Err(format!("x86 label l{} is not bound", label.index()));
        }
        let mut code = self.code;
        crate::jumps::finish(&mut code);
        let program = Allocated {
            code,
            functions: self.functions,
            constants: Constants::default(),
        };
        program.verify()?;
        Ok(program)
    }

    fn push(&mut self, inst: Inst) {
        self.code.push(inst);
    }

    /// Write what follows for what source wrote at `line`.
    pub(crate) const fn write_at(&mut self, line: Line) {
        self.code.write_at(line);
    }

    pub(crate) fn xor_self(&mut self, dst: Reg) {
        self.push(Inst::XorSelf { dst });
    }

    pub(crate) fn mov_reg(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.push(Inst::Move { dst, src, width });
    }

    pub(crate) fn exchange(&mut self, left: Reg, right: Reg) {
        self.push(Inst::Exchange { left, right });
    }

    pub(crate) fn push_imm8(&mut self, value: i8) {
        self.push(Inst::PushImmediate(value));
    }

    pub(crate) fn push_reg(&mut self, src: Reg) {
        self.push(Inst::PushRegister { src });
    }

    pub(crate) fn pop(&mut self, dst: Reg) {
        self.push(Inst::Pop { dst });
    }

    pub(crate) fn mov_imm32(&mut self, dst: Reg, value: u32) {
        self.push(Inst::MoveImmediate32 { dst, value });
    }

    pub(crate) fn mov_sext_imm32(&mut self, dst: Reg, value: i32) {
        self.push(Inst::MoveSignExtendedImmediate32 { dst, value });
    }

    pub(crate) fn packed(&mut self, op: Packed, dst: Reg, src: Reg) {
        self.push(Inst::Packed { op, dst, src });
        if matches!(op, Packed::StoreFloats(..)) {
            self.bytes(ByteVector::ZeroUpper, Lanes::ThirtyTwo);
        }
    }

    pub(crate) fn bytes(&mut self, op: ByteVector, lanes: Lanes) {
        self.push(Inst::Bytes { op, lanes });
    }

    pub(crate) fn mov_imm64(&mut self, dst: Reg, value: u64) {
        self.push(Inst::MoveImmediate64 { dst, value });
    }

    pub(crate) fn load_indexed(
        &mut self,
        width: MemoryWidth,
        dst: Reg,
        address: IndexedAddress,
        displacement: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        self.push(Inst::LoadIndexed {
            width,
            dst,
            base,
            index,
            scale,
            displacement,
        });
    }

    pub(crate) fn load(&mut self, width: MemoryWidth, dst: Reg, base: Reg, displacement: i32) {
        self.push(Inst::Load {
            width,
            dst,
            base,
            displacement,
        });
    }

    pub(crate) fn store_indexed(
        &mut self,
        width: MemoryWidth,
        src: Reg,
        address: IndexedAddress,
        displacement: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        self.push(Inst::StoreIndexed {
            width,
            src,
            base,
            index,
            scale,
            displacement,
        });
    }

    /// Writes directly the instruction that [`Self::fold_store_immediate`]
    /// leaves.
    #[cfg(test)]
    pub(crate) fn store_immediate(
        &mut self,
        width: MemoryWidth,
        address: Address,
        displacement: i32,
        immediate: i32,
    ) {
        let Address { base, index, scale } = address;
        self.push(Inst::StoreImmediate {
            width,
            base,
            index,
            scale,
            displacement,
            immediate,
        });
    }

    pub(crate) fn store(&mut self, width: MemoryWidth, src: Reg, base: Reg, displacement: i32) {
        self.push(Inst::Store {
            width,
            src,
            base,
            displacement,
        });
    }

    pub(crate) fn narrow(&mut self, target: Reg, bits: u16) {
        if !self.code.labelled_from(self.code.insts().len())
            && bits == 32
            && let Some(Inst::Alu { op, dst, bits, .. } | Inst::AluImmediate { op, dst, bits, .. }) =
                self.code.insts_mut().last_mut()
            && *dst == target
            && op.writes_plain_result()
        {
            // A 32-bit result clears the high half. The low half is the same
            // even for an immediate sign-extended to 64 bits.
            *bits = 32;
            return;
        }
        if !self.code.labelled_from(self.code.insts().len())
            && bits == 32
            && let Some(Inst::Add3 { dst, width, .. }) = self.code.insts_mut().last_mut()
            && *dst == target
        {
            *width = RegisterWidth::Low32;
            return;
        }
        self.push(Inst::Narrow { dst: target, bits });
    }

    /// Tests the low `bits` of what `dst` was just copied from, in place of
    /// the copy, for a `dst` nothing reads but the flags. Whether it did:
    /// the flags then say `NotEqual` where those bits are not all zero.
    pub(crate) fn test_low_bits_of_copied(&mut self, dst: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        let Some(&Inst::Move { dst: copy, src, .. }) = self.code.insts().last() else {
            return false;
        };
        if copy != dst || !(1..=7).contains(&bits) || src.is_xmm() || self.code.labelled_from(len) {
            return false;
        }
        self.code.remove(len - 1);
        self.push(Inst::TestLowBits { src, bits });
        true
    }

    pub(crate) fn shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        if direction == ShiftDirection::Left && by == 1 && bits > 32 && self.double_copied(dst) {
            return;
        }
        self.push(Inst::Shift {
            direction,
            dst,
            by,
            bits,
        });
    }

    /// Doubles what `dst` was just copied from into `dst`, in place of the
    /// copy, as one `lea`. Whether it did.
    fn double_copied(&mut self, dst: Reg) -> bool {
        let Some(src) = self.copied_before(dst, self.code.insts().len()) else {
            return false;
        };
        self.code.remove(self.code.insts().len() - 1);
        self.add3(dst, src, Some(src), 0);
        true
    }

    /// The register the instruction before `end` copied the word in `dst`
    /// from.
    fn copied_before(&self, dst: Reg, end: usize) -> Option<Reg> {
        let Some(&Inst::Move {
            dst: copy,
            src,
            width: RegisterWidth::Word,
        }) = self.code.insts()[..end].last()
        else {
            return None;
        };
        (copy == dst && !src.is_xmm() && !self.code.labelled_from(end)).then_some(src)
    }

    /// Makes a copy into `dst` and the constant just subtracted from it one
    /// `lea`, which sets no flags.
    pub(crate) fn subtract_from_copied(&mut self, dst: Reg) {
        let len = self.code.insts().len();
        if let Some(&Inst::AluImmediate {
            op: Alu::Subtract,
            dst: from,
            immediate,
            bits: 33..,
        }) = self.code.insts().last()
            && from == dst
            && let Some(plus) = immediate.checked_neg()
            && let Some(base) = self.copied_before(dst, len - 1)
        {
            self.code.remove(len - 1);
            self.code.remove(len - 2);
            self.add3(dst, base, None, plus);
        }
    }

    pub(crate) fn rotate_left(&mut self, dst: Reg, src: Reg, bits: u16, by: Option<u8>) {
        self.push(Inst::RotateLeft { dst, src, bits, by });
    }

    pub(crate) fn shift_by_count(&mut self, direction: ShiftDirection, dst: Reg) {
        self.push(Inst::ShiftByCount { direction, dst });
    }

    pub(crate) fn shift_anywhere(
        &mut self,
        direction: ShiftDirection,
        dst: Reg,
        src: Reg,
        count: Reg,
    ) {
        self.push(Inst::ShiftAnywhere {
            direction,
            dst,
            src,
            count,
        });
    }

    pub(crate) fn bit_scan(
        &mut self,
        direction: ScanDirection,
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    ) {
        self.push(Inst::BitScan {
            direction,
            dst,
            src,
            width,
        });
    }

    pub(crate) fn pop_count(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.push(Inst::PopCount { dst, src, width });
    }

    pub(crate) fn swap_bytes(&mut self, dst: Reg, width: RegisterWidth) {
        self.push(Inst::SwapBytes { dst, width });
    }

    pub(crate) fn multiply(&mut self, dst: Reg, src: Reg) {
        self.push(Inst::Multiply { dst, src });
    }

    /// Returns whether the constant just written into `src` could be folded
    /// into the multiply as an immediate.
    pub(crate) fn fold_multiply_immediate(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        let Some(immediate) = self.remove_written_constant(src, bits) else {
            return false;
        };
        let src = self.multiply_source(dst, bits);
        self.push(match immediate {
            3 | 5 | 9 => Inst::Scale {
                dst,
                src,
                times: u8::try_from(immediate).expect("a small multiplier"),
                plus: 0,
                bits,
            },
            _ => Inst::MultiplyImmediate {
                dst,
                src,
                immediate,
                bits,
            },
        });
        true
    }

    /// A copy immediately before a multiply can feed its source register
    /// directly. A label can also reach the multiply with the copy skipped,
    /// and `imul` cannot read an XMM register, where the allocator may keep
    /// an integer.
    fn multiply_source(&mut self, dst: Reg, bits: u16) -> Reg {
        let insts = self.code.insts();
        let Some(&Inst::Move {
            dst: copied,
            src,
            width,
        }) = insts.last()
        else {
            return dst;
        };
        let at = insts.len() - 1;
        if copied != dst
            || width != RegisterWidth::Word
            || bits <= 32
            || src.is_xmm()
            || self.code.labelled_from(at + 1)
        {
            return dst;
        }
        self.code.remove(at);
        src
    }

    pub(crate) fn divide(&mut self, divisor: Reg, width: RegisterWidth) {
        self.push(Inst::Divide { divisor, width });
    }

    pub(crate) fn increment(&mut self, dst: Reg) {
        self.push(Inst::Increment { dst });
    }

    pub(crate) fn multiply_wide(&mut self) {
        self.push(Inst::MultiplyWide);
    }

    pub(crate) fn high_product(&mut self, dst: Reg, src: Reg) {
        self.push(Inst::HighProduct { dst, src });
    }

    pub(crate) fn float_compare(&mut self, left: Reg, right: Reg, bits: u16) {
        self.push(Inst::FloatCompare { left, right, bits });
    }

    pub(crate) fn truncate(&mut self, bits: u16, dst: Reg, src: Reg) {
        self.push(Inst::Truncate { dst, src, bits });
    }

    /// Clear the register first: the conversion keeps the lanes above, and
    /// would wait for whatever wrote them last.
    pub(crate) fn float_of_whole(&mut self, bits: u16, dst: Reg, src: Reg) {
        self.float_bits(Bitwise::Xor, dst, dst, dst);
        self.push(Inst::FloatOfWhole { dst, src, bits });
    }

    pub(crate) fn float_mask(
        &mut self,
        test: FloatTest,
        dst: Reg,
        [left, right]: [Reg; 2],
        bits: u16,
    ) {
        self.push(Inst::FloatMask {
            test,
            dst,
            left,
            right,
            bits,
        });
    }

    pub(crate) fn float_blend(
        &mut self,
        dst: Reg,
        mask: Reg,
        [then, otherwise]: [Reg; 2],
        bits: u16,
    ) {
        self.push(Inst::FloatBlend {
            dst,
            mask,
            then,
            otherwise,
            bits,
        });
    }

    pub(crate) fn float_bits(&mut self, op: Bitwise, dst: Reg, left: Reg, right: Reg) {
        self.push(Inst::FloatBits {
            op,
            dst,
            left,
            right,
        });
    }

    /// Reads a constant just loaded into `src` where it is instead, past
    /// moves and spills of other registers, when `src` is a vector register
    /// the load wrote for this reader alone.
    pub(crate) fn fold_float_constant(&mut self, src: Reg) -> Option<u64> {
        let insts = self.code.insts();
        let past = |inst: &Inst| match *inst {
            Inst::StoreFrame { src: stored, .. } => stored != src,
            Inst::LoadFrame { dst, .. } => dst != src,
            Inst::Move {
                dst, src: moved, ..
            } => dst != src && moved != src,
            _ => false,
        };
        let end = insts.len() - insts.iter().rev().take_while(|inst| past(inst)).count();
        let at = end.checked_sub(1)?;
        if self.code.labelled_from(at) {
            return None;
        }
        let Inst::LoadConstant { dst, value } = insts[at] else {
            return None;
        };
        if dst != src {
            return None;
        }
        self.code.remove(at);
        Some(value)
    }

    /// The load that wrote `loaded`, and what it read, where the next
    /// instruction can read the memory itself. Nothing since the load writes
    /// memory or `loaded`, or reads `loaded`. A register of the address may
    /// only have had a constant added, which the displacement takes back.
    fn load_of(&self, loaded: Reg) -> Option<(usize, MemoryWidth, Memory)> {
        let insts = self.code.insts();
        let mut written = Vec::new();
        let mut added = Vec::new();
        for at in (0..insts.len()).rev().take(LOAD_REACH) {
            if self.code.labelled_from(at + 1) {
                return None;
            }
            if let Inst::LoadFrame { dst, slot } = insts[at]
                && dst == loaded
            {
                return Some((at, MemoryWidth::Word, Memory::Frame(slot)));
            }
            let Some((width, address, displacement)) = loaded_from(&insts[at], loaded) else {
                match constant_added(&insts[at]) {
                    Some((reg, _)) if reg == loaded => return None,
                    Some(sum) => added.push(sum),
                    None => written.push(register_written_only(&insts[at], loaded)?),
                }
                continue;
            };
            let moved = written.contains(&address.base)
                || address.index.is_some_and(|index| written.contains(&index));
            if moved {
                return None;
            }
            let displacement = address.before(&added, displacement)?;
            return Some((at, width, Memory::At(address, displacement)));
        }
        None
    }

    /// Where the load that wrote `loaded`, for the next instruction alone,
    /// read it, once that instruction is to read the memory itself.
    pub(crate) fn fold_float_load(&mut self, loaded: Reg, bits: u16) -> Option<(Address, i32)> {
        let (at, width, memory) = self.load_of(loaded)?;
        // A binary32 operation reads the low half of a word.
        let holds = width == MemoryWidth::Word || (width == MemoryWidth::Bits32 && bits == 32);
        let Memory::At(address, displacement) = memory else {
            return None;
        };
        if !holds {
            return None;
        }
        self.code.remove(at);
        Some((address, displacement))
    }

    /// Compare the number a load wrote to `loaded`, for this comparison
    /// alone, in memory instead.
    pub(crate) fn fold_compared_load(&mut self, loaded: Reg, against: Against, bits: u16) -> bool {
        let Some((at, width, memory)) = self.load_of(loaded) else {
            return false;
        };
        let compared = RegisterWidth::of(bits);
        let width = match (memory, compared) {
            (Memory::Frame(_), RegisterWidth::Low32) => MemoryWidth::Bits32,
            _ => width,
        };
        // A narrower load cleared the bits above it, so what it is compared
        // with must have none there either.
        let holds = match (width, against) {
            (MemoryWidth::Word, _) => compared == RegisterWidth::Word,
            (MemoryWidth::Bits32, Against::Immediate(immediate)) => {
                compared == RegisterWidth::Low32 || immediate >= 0
            }
            // A longer immediate would change the length of the instruction
            // by its prefix, which decodes slowly.
            (MemoryWidth::Bits16, Against::Immediate(immediate)) => (0..=0x7F).contains(&immediate),
            (MemoryWidth::Byte, Against::Immediate(immediate)) => (0..=0xFF).contains(&immediate),
            (MemoryWidth::Bits32, _) => bits <= 32,
            (MemoryWidth::Bits16, _) => bits <= 16,
            (MemoryWidth::Byte, _) => bits <= 8,
        };
        if !holds {
            return false;
        }
        self.code.remove(at);
        self.compare_memory(width, memory, against);
        true
    }

    pub(crate) fn compare_memory(&mut self, width: MemoryWidth, memory: Memory, against: Against) {
        self.push(Inst::CompareMemory {
            width,
            memory,
            against,
        });
    }

    /// As [`Self::fold_compared_load`], for the comparison with an immediate
    /// just written.
    pub(crate) fn fold_compared_immediate(&mut self, loaded: Reg) -> bool {
        let Some(end) = self.code.insts().len().checked_sub(1) else {
            return false;
        };
        let compare = self.code.insts()[end];
        let (immediate, bits) = match compare {
            Inst::Alu {
                op: Alu::Test,
                dst,
                src,
                bits,
            } if dst == loaded && src == loaded => (0, bits),
            Inst::AluImmediate {
                op: Alu::Compare,
                dst,
                immediate,
                bits,
            } if dst == loaded => (immediate, bits),
            _ => return false,
        };
        if self.code.labelled_from(end) {
            return false;
        }
        self.code.remove(end);
        let folded = self.fold_compared_load(loaded, Against::Immediate(immediate), bits);
        if !folded {
            self.push(compare);
        }
        folded
    }

    pub(crate) fn float_load(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        address: Address,
        displacement: i32,
    ) {
        self.push(Inst::FloatLoad {
            float,
            dst,
            left,
            address,
            displacement,
        });
    }

    pub(crate) fn float_compare_load(
        &mut self,
        left: Reg,
        address: Address,
        displacement: i32,
        bits: u16,
    ) {
        self.push(Inst::FloatCompareLoad {
            left,
            address,
            displacement,
            bits,
        });
    }

    pub(crate) fn float_with_constant(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        value: u64,
    ) {
        self.push(Inst::FloatWithConstant {
            float,
            dst,
            left,
            value,
        });
    }

    pub(crate) fn float_compare_constant(&mut self, left: Reg, value: u64, bits: u16) {
        self.push(Inst::FloatCompareConstant { left, value, bits });
    }

    /// Zero is written by clearing the register, and any other number loaded.
    pub(crate) fn float_constant(&mut self, dst: Reg, value: u64) {
        if value == 0 {
            self.float_bits(Bitwise::Xor, dst, dst, dst);
        } else {
            self.push(Inst::LoadConstant { dst, value });
        }
    }

    pub(crate) fn float(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        right: Option<Reg>,
    ) {
        self.push(Inst::Float {
            float,
            dst,
            left,
            right,
        });
    }

    pub(crate) fn syscall(&mut self) {
        self.push(Inst::Syscall);
    }

    pub(crate) fn load_thread(&mut self, dst: Reg, displacement: i32) {
        self.push(Inst::LoadThread { dst, displacement });
    }

    pub(crate) fn load_shared(&mut self, dst: Reg, base: Reg) {
        self.push(Inst::LoadShared { dst, base });
    }

    pub(crate) fn exchange_memory(&mut self, base: Reg, with: Reg) {
        self.push(Inst::ExchangeMemory { base, with });
    }

    pub(crate) fn cpuid(&mut self) {
        self.push(Inst::Cpuid);
    }

    pub(crate) fn xgetbv(&mut self) {
        self.push(Inst::Xgetbv);
    }

    pub(crate) fn repeat_string(&mut self, string: StringMove) {
        self.push(Inst::RepeatString(string));
    }

    pub(crate) fn halt(&mut self) {
        self.push(Inst::Halt);
    }

    /// The exit keeps only the low byte of the status.
    ///
    /// A narrowing to fewer bits removes more than the exit does, so it stays.
    pub(crate) fn omit_redundant_exit_narrow(&mut self) {
        let len = self.code.insts().len();
        match self.code.insts().get(len.saturating_sub(2)..) {
            Some(
                [
                    Inst::Narrow {
                        dst: narrowed,
                        bits,
                    },
                    Inst::Move {
                        dst: Reg::Rdi,
                        src,
                        width: RegisterWidth::Word,
                    },
                ],
            ) if narrowed == src && *bits == 8 => {
                self.code.remove(len - 2);
                let Some(Inst::Move { width, .. }) = self.code.insts_mut().last_mut() else {
                    unreachable!("the matched exit transfer remains last");
                };
                *width = RegisterWidth::Low32;
            }
            _ if matches!(
                self.code.insts().last(),
                Some(Inst::Narrow {
                    dst: Reg::Rdi,
                    bits: 8
                })
            ) =>
            {
                self.code.remove(len - 1);
            }
            _ => {}
        }
    }

    pub(crate) fn load_slot(&mut self, dst: Reg, slot: FrameSlot) {
        self.push(Inst::LoadFrame { dst, slot });
    }

    pub(crate) fn store_slot(&mut self, src: Reg, slot: FrameSlot) {
        self.push(Inst::StoreFrame { src, slot });
    }

    pub(crate) fn open_frame(&mut self, slots: u32) {
        self.push(Inst::OpenFrame { slots });
    }

    pub(crate) fn close_frame(&mut self, slots: u32) {
        self.push(Inst::CloseFrame { slots });
    }

    pub(crate) fn alu(&mut self, op: Alu, dst: Reg, src: Reg, bits: u16) {
        self.push(Inst::Alu { op, dst, src, bits });
    }

    pub(crate) fn alu_immediate(&mut self, op: Alu, dst: Reg, immediate: i32, bits: u16) {
        self.push(Inst::AluImmediate {
            op,
            dst,
            immediate,
            bits,
        });
    }

    /// Zero is below a register exactly when the register is not zero.
    ///
    /// After a fold, the flags say `NotEqual` where zero was below.
    pub(crate) fn fold_zero_below(&mut self, zero: Reg, right: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        if self.code.labelled_from(len) {
            return false;
        }
        match self.code.insts().last() {
            Some(&Inst::XorSelf { dst }) if dst == zero && zero != right => {
                self.code.remove(len - 1);
                self.alu(Alu::Test, right, right, bits);
                true
            }
            _ => false,
        }
    }

    /// Whether the instruction just written added `addend` into `sum`, so
    /// the carry says `sum` is below `addend`, as a comparison would.
    pub(crate) fn is_carry_of_sum(&self, sum: Reg, addend: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        matches!(
            self.code.insts().last(),
            Some(&Inst::Alu { op: Alu::Add, dst, src, bits: width })
                if dst == sum && src == addend && dst != src && width == bits
        ) && !self.code.labelled_from(len)
    }

    /// An unsigned word is below its high bit alone when its sign bit is clear.
    ///
    /// The caller checks that the comparison is the only use of the constant.
    pub(crate) fn fold_below_sign_bit(&mut self, dst: Reg, src: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        let Some(last) = self.code.insts().last() else {
            return false;
        };
        let (mask_reg, mask) = match (*last, bits) {
            (Inst::MoveImmediate32 { dst, value }, 32) => (dst, u64::from(value)),
            (Inst::MoveImmediate64 { dst, value }, 64) => (dst, value),
            _ => return false,
        };
        if mask_reg != src || src == dst || mask != 1 << (bits - 1) || self.code.labelled_from(len)
        {
            return false;
        }
        self.code.remove(len - 1);
        self.alu(Alu::Test, dst, dst, bits);
        true
    }

    /// The flags are unchanged.
    pub(crate) fn add3(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32) {
        let (base, index) = match index {
            // `rsp` cannot be an index, so it must be the base.
            Some(Reg::Rsp) => (Reg::Rsp, Some(base)),
            // `rbp` or `r13` as a base needs a displacement, even of zero.
            // The other register as the base needs none.
            Some(other) if base != Reg::Rsp && plus == 0 && base.low() == 5 && other.low() != 5 => {
                (other, Some(base))
            }
            _ => (base, index),
        };
        self.push(Inst::Add3 {
            dst,
            base,
            index,
            plus,
            width: RegisterWidth::Word,
        });
    }

    pub(crate) fn scaled_add(
        &mut self,
        dst: Reg,
        address: IndexedAddress,
        plus: i32,
        width: RegisterWidth,
    ) {
        self.push(Inst::ScaledAdd {
            dst,
            address,
            plus,
            width,
        });
    }

    pub(crate) fn fold_add3(&mut self, dst: Reg, base: Reg, constant: Reg, bits: u16) -> bool {
        if base == constant {
            return false;
        }
        let Some(plus) = self.remove_written_constant(constant, bits) else {
            return false;
        };
        self.sum(dst, base, None, plus, bits);
        true
    }

    /// [`Self::add3`] of numbers of `bits`, which in 32 or fewer clears the
    /// high half as `add` does.
    pub(crate) fn sum(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32, bits: u16) {
        self.add3(dst, base, index, plus);
        if bits <= 32 {
            self.narrow(dst, 32);
        }
    }

    pub(crate) fn fold_alu_immediate(&mut self, op: Alu, dst: Reg, src: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        // A test of a register against itself sets the same flags as a
        // comparison with zero and needs no immediate.
        if op == Alu::Compare
            && let Some(&Inst::XorSelf { dst: materialized }) = self.code.insts().last()
            && materialized == src
        {
            self.code.remove(len - 1);
            self.push(Inst::Alu {
                op: Alu::Test,
                dst,
                src: dst,
                bits,
            });
            return true;
        }
        let Some(immediate) = self.remove_written_constant(src, bits) else {
            return false;
        };
        if op == Alu::Add && self.displace_scale(dst, immediate, bits) {
            return true;
        }
        self.push(Inst::AluImmediate {
            op,
            dst,
            immediate,
            bits,
        });
        true
    }

    /// Spills, reloads and moves of other registers may follow the constant,
    /// because an allocator often spills the register an operation is about
    /// to overwrite just before the operation.
    fn remove_written_constant(&mut self, src: Reg, bits: u16) -> Option<i32> {
        let insts = self.code.insts();
        let past = |inst: &Inst| match *inst {
            Inst::StoreFrame { src: stored, .. } => stored != src,
            Inst::LoadFrame { dst, .. } => dst != src,
            Inst::Move {
                dst, src: moved, ..
            } => dst != src && moved != src,
            _ => false,
        };
        let end = insts.len() - insts.iter().rev().take_while(|inst| past(inst)).count();
        let WrittenConstant {
            instructions: written,
            immediate,
        } = written_constant(&insts[..end], src, bits)?;
        // A jump to the first instruction still enters the replacement.
        // A jump into or past the materialization could skip the constant.
        if self.code.labelled_from(end - written + 1) {
            return None;
        }
        for at in (end - written..end).rev() {
            self.code.remove(at);
        }
        Some(immediate)
    }

    /// Storing the constant itself needs one instruction and no register.
    pub(crate) fn fold_store_immediate(
        &mut self,
        width: MemoryWidth,
        src: Reg,
        address: Address,
        displacement: i32,
    ) -> bool {
        let len = self.code.insts().len();
        // A jump to the constant enters the store in its place.
        if self.code.labelled_from(len) || src.is_xmm() {
            return false;
        }
        let bits = match width {
            MemoryWidth::Word => 64,
            _ => 32,
        };
        let immediate = if matches!(self.code.insts().last(), Some(&Inst::XorSelf { dst }) if dst == src)
        {
            self.code.remove(len - 1);
            0
        } else if let Some(immediate) = self.remove_written_constant(src, bits) {
            immediate
        } else {
            return false;
        };
        let Address { base, index, scale } = address;
        self.push(Inst::StoreImmediate {
            width,
            base,
            index,
            scale,
            displacement,
            immediate,
        });
        true
    }

    fn displace_scale(&mut self, dst: Reg, immediate: i32, bits: u16) -> bool {
        let len = self.code.insts().len();
        if len == 0 || self.code.labelled_from(len) {
            return false;
        }
        let Some(Inst::Scale {
            dst: scaled_dst,
            plus,
            bits: scaled,
            ..
        }) = self.code.insts_mut().last_mut()
        else {
            return false;
        };
        let Some(sum) = plus.checked_add(immediate) else {
            return false;
        };
        if *scaled_dst != dst || *scaled != bits {
            return false;
        }
        *plus = sum;
        true
    }

    pub(crate) fn set_if(&mut self, condition: Condition, dst: Reg) {
        self.push(Inst::SetIf { condition, dst });
    }

    pub(crate) fn move_if(&mut self, condition: Condition, dst: Reg, src: Reg) {
        self.push(Inst::MoveIf {
            condition,
            dst,
            src,
        });
    }

    pub(crate) fn load_data_address(&mut self, dst: Reg, data: DataId) {
        self.push(Inst::LoadDataAddress { dst, data });
    }

    pub(crate) fn call_register(&mut self, target: Reg) {
        self.push(Inst::CallRegister { target });
    }

    pub(crate) fn call(&mut self, target: Label) {
        self.push(Inst::Call { target });
    }

    /// The call counts only where nothing may land after it, so that what
    /// follows always follows the call.
    pub(crate) fn last_call(&self) -> Option<Label> {
        let at = self.code.insts().len().checked_sub(1)?;
        match self.code.insts()[at] {
            Inst::Call { target } if !self.code.labelled_from(at + 1) => Some(target),
            _ => None,
        }
    }

    pub(crate) fn remove_last_call(&mut self) {
        let at = self.code.insts().len() - 1;
        debug_assert!(matches!(self.code.insts()[at], Inst::Call { .. }));
        self.code.remove(at);
    }

    pub(crate) fn ret(&mut self) {
        self.push(Inst::Return);
    }

    pub(crate) fn jump(&mut self, target: Label) {
        self.push(Inst::Jump {
            condition: None,
            target,
        });
    }

    /// The condition the flags already give for the low `bits` of `reg` not
    /// being zero, which a branch reads rather than testing `reg` again.
    pub(crate) fn nonzero_by_flags(&self, reg: Reg, bits: u16) -> Option<Condition> {
        self.nonzero_by_flags_at(self.code.insts().len(), reg, bits)
    }

    fn nonzero_by_flags_at(&self, end: usize, reg: Reg, tested: u16) -> Option<Condition> {
        let at = self.flags_writer(reg, end)?;
        let says_zero = match self.code.insts()[at] {
            Inst::SetIf { condition, .. } => return Some(condition),
            Inst::Narrow { bits, .. } => Narrowing::of(bits).sets_flags(),
            Inst::Alu { op, bits, .. } | Inst::AluImmediate { op, bits, .. } => {
                can_skip_zero_test(op, bits, tested)
            }
            Inst::Shift { by, bits, .. } => shift_sets_zero(by, bits, tested),
            _ => false,
        };
        says_zero.then_some(Condition::NotEqual)
    }

    /// A comparison used only to test its result against zero can branch
    /// on the opposite condition without materializing a boolean.
    pub(crate) fn fold_test_of_condition(&mut self, reg: Reg) -> Option<Condition> {
        let insts = self.code.insts();
        let [
            ..,
            Inst::SetIf { condition, dst },
            Inst::Alu {
                op: Alu::Test,
                dst: left,
                src: right,
                ..
            },
        ] = *insts
        else {
            return None;
        };
        let last = insts.len() - 1;
        if dst != reg || left != reg || right != reg || self.code.labelled_from(last) {
            return None;
        }
        self.code.remove(last);
        self.code.remove(last - 1);
        Some(condition.inverse())
    }

    /// After a drop, only whether `reg` is zero reads the same; the carry
    /// flag differs.
    pub(crate) fn drop_zero_test(&mut self, reg: Reg, bits: u16) -> bool {
        let len = self.code.insts().len();
        if len == 0
            || self.code.labelled_from(len - 1)
            || self.code.insts()[len - 1]
                != (Inst::Alu {
                    op: Alu::Test,
                    dst: reg,
                    src: reg,
                    bits,
                })
        {
            return false;
        }
        let redundant = self.nonzero_by_flags_at(len - 1, reg, bits) == Some(Condition::NotEqual);
        if redundant {
            self.code.remove(len - 1);
        }
        redundant
    }

    /// The instruction before `end` that wrote `reg`, where nothing since has
    /// changed the flags.
    fn flags_writer(&self, reg: Reg, end: usize) -> Option<usize> {
        let insts = self.code.insts();
        let mut at = end;
        loop {
            at = at.checked_sub(1)?;
            if self.code.labelled_from(at + 1) {
                return None;
            }
            match insts[at] {
                inst if inst.keeps(reg) => {}
                Inst::SetIf { dst, .. }
                | Inst::Narrow { dst, .. }
                | Inst::Alu { dst, .. }
                | Inst::AluImmediate { dst, .. }
                | Inst::Shift { dst, .. }
                    if dst == reg =>
                {
                    return Some(at);
                }
                _ => return None,
            }
        }
    }

    pub(crate) fn jump_if(&mut self, condition: Condition, target: Label) {
        self.push(Inst::Jump {
            condition: Some(condition),
            target,
        });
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

/// A step at 32 bits or fewer clears the register above them, so a test at
/// any width reads it alike, but the flags of a whole word do not describe
/// its low half.
const fn can_skip_zero_test(op: Alu, wrote: u16, tested: u16) -> bool {
    op.writes_plain_result() && (wrote <= 32 || tested > 32)
}

/// How far back an operation looks for the load of its operand. A
/// loop that loads an element and then computes what to multiply it by has
/// ten instructions between.
const LOAD_REACH: usize = 16;

/// What a load into `loaded` read: how much, and from where.
fn loaded_from(inst: &Inst, loaded: Reg) -> Option<(MemoryWidth, Address, i32)> {
    let (width, dst, base, index, scale, displacement) = match *inst {
        Inst::Load {
            width,
            dst,
            base,
            displacement,
        } => (width, dst, base, None, 0, displacement),
        Inst::LoadIndexed {
            width,
            dst,
            base,
            index,
            scale,
            displacement,
        } => (width, dst, base, Some(index), scale, displacement),
        _ => return None,
    };
    if dst != loaded {
        return None;
    }
    Some((width, Address { base, index, scale }, displacement))
}

/// The register an instruction adds a constant to at word width, and the
/// constant, where it writes nothing else but the flags.
fn constant_added(inst: &Inst) -> Option<(Reg, i32)> {
    match *inst {
        Inst::AluImmediate {
            op: Alu::Add,
            dst,
            immediate,
            bits: 64,
        } => Some((dst, immediate)),
        Inst::AluImmediate {
            op: Alu::Subtract,
            dst,
            immediate,
            bits: 64,
        } => Some((dst, immediate.checked_neg()?)),
        Inst::Increment { dst } => Some((dst, 1)),
        Inst::Add3 {
            dst,
            base,
            index: None,
            plus,
            width: RegisterWidth::Word,
        } if dst == base => Some((dst, plus)),
        _ => None,
    }
}

/// The one register an instruction writes, where it writes nothing else but
/// the flags: it writes no memory, goes nowhere, and does not read `kept`.
fn register_written_only(inst: &Inst, kept: Reg) -> Option<Reg> {
    let (dst, read) = match *inst {
        Inst::LoadFrame { dst, .. }
        | Inst::LoadConstant { dst, .. }
        | Inst::LoadDataAddress { dst, .. }
        | Inst::XorSelf { dst }
        | Inst::MoveImmediate32 { dst, .. }
        | Inst::MoveSignExtendedImmediate32 { dst, .. }
        | Inst::MoveImmediate64 { dst, .. }
        | Inst::AluImmediate { dst, .. } => (dst, [None, None]),
        Inst::Load { dst, base, .. } => (dst, [Some(base), None]),
        Inst::LoadIndexed {
            dst, base, index, ..
        } => (dst, [Some(base), Some(index)]),
        Inst::Add3 {
            dst, base, index, ..
        } => (dst, [Some(base), index]),
        Inst::ScaledAdd { dst, address, .. } => (dst, [Some(address.base), Some(address.index)]),
        Inst::Move { dst, src, .. } => (dst, [Some(src), None]),
        Inst::Float {
            dst, left, right, ..
        } => (dst, [Some(left), right]),
        Inst::FloatLoad { dst, left, .. } | Inst::FloatWithConstant { dst, left, .. } => {
            (dst, [Some(left), None])
        }
        _ => return None,
    };
    (dst != kept && !read.contains(&Some(kept))).then_some(dst)
}

/// A shift by a constant other than zero sets the zero flag by what it
/// wrote, as an operation of [`can_skip_zero_test`] does; a shift by zero
/// leaves the flags as they were.
const fn shift_sets_zero(by: u8, wrote: u16, tested: u16) -> bool {
    by != 0 && (wrote <= 32 || tested > 32)
}

struct WrittenConstant {
    instructions: usize,
    immediate: i32,
}

impl WrittenConstant {
    const fn new(instructions: usize, immediate: i32) -> Self {
        Self {
            instructions,
            immediate,
        }
    }
}

/// A move counts only where the operation's immediate sign-extends to the
/// value the move wrote.
fn written_constant(insts: &[Inst], src: Reg, bits: u16) -> Option<WrittenConstant> {
    match insts {
        [
            ..,
            Inst::PushImmediate(immediate),
            Inst::Pop { dst: materialized },
        ] if *materialized == src => Some(WrittenConstant::new(2, i32::from(*immediate))),
        [
            ..,
            Inst::MoveSignExtendedImmediate32 {
                dst: materialized,
                value,
            },
        ] if *materialized == src => Some(WrittenConstant::new(1, *value)),
        [
            ..,
            Inst::MoveImmediate32 {
                dst: materialized,
                value,
            },
        ] if *materialized == src && (bits <= 32 || i32::try_from(*value).is_ok()) => {
            Some(WrittenConstant::new(1, value.cast_signed()))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A channel's end reads whether the other is closed and then what it
    /// wrote. Folding the first read into its comparison would swap the two.
    #[test]
    fn shared_load_stays_before_later_loads() {
        let mut builder = Assembler::default();
        builder.load_shared(Reg::Rax, Reg::Rdi);
        builder.load_shared(Reg::Rcx, Reg::Rsi);
        assert!(!builder.fold_compared_load(Reg::Rax, Against::Immediate(0), 64));
        assert_eq!(builder.finish().unwrap().instructions().len(), 2);

        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 0);
        builder.load(MemoryWidth::Word, Reg::Rcx, Reg::Rsi, 0);
        assert!(builder.fold_compared_load(Reg::Rax, Against::Immediate(0), 64));
    }

    #[test]
    fn rejects_unbound_label() {
        let mut builder = Assembler::default();
        let target = builder.label();
        builder.jump(target);
        let error = builder.finish().unwrap_err();
        assert_eq!(error, "x86 label l0 is not bound");
    }

    #[test]
    fn frame_slots_stay_symbolic() {
        let mut builder = Assembler::default();
        let slot = FrameSlot::at(3);
        builder.load_slot(Reg::Rax, slot);
        let program = builder.finish().unwrap();
        assert_eq!(
            program.instructions(),
            &[Inst::LoadFrame {
                dst: Reg::Rax,
                slot
            }]
        );
    }

    #[test]
    fn a_zero_test_can_reverse_a_condition_only_inside_one_block() {
        for join in [false, true] {
            let mut b = Assembler::default();
            b.set_if(Condition::NotAbove, Reg::Rax);
            if join {
                let label = b.label();
                b.bind(label);
            }
            b.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
            assert_eq!(
                b.fold_test_of_condition(Reg::Rax),
                (!join).then_some(Condition::Above)
            );
            assert_eq!(
                b.finish().unwrap().instructions().len(),
                if join { 2 } else { 0 }
            );
        }
    }

    #[test]
    fn arithmetic_can_write_just_the_low_half() {
        let mut b = Assembler::default();
        b.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rax, 32);
        assert!(b.is_carry_of_sum(Reg::Rax, Reg::Rcx, 32));
        assert!(!b.is_carry_of_sum(Reg::Rax, Reg::Rcx, 64));
        b.alu_immediate(Alu::Xor, Reg::Rcx, -1, 64);
        b.narrow(Reg::Rcx, 32);
        assert!(matches!(
            b.finish().unwrap().instructions(),
            [
                Inst::Alu { bits: 32, .. },
                Inst::AluImmediate {
                    bits: 32,
                    immediate: -1,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn narrowing_keeps_other_inputs_and_carries() {
        let mut b = Assembler::default();
        b.alu(Alu::AddCarry, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rax, 32);
        b.alu(Alu::Xor, Reg::Rax, Reg::Rcx, 64);
        b.narrow(Reg::Rcx, 32);
        b.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        let join = b.label();
        b.bind(join);
        b.narrow(Reg::Rax, 32);
        assert_eq!(b.finish().unwrap().instructions().len(), 6);
    }

    #[test]
    fn narrows_a_sum_only_where_it_was_just_made() {
        let narrowed = |dst, bits, labelled: bool| {
            let mut b = Assembler::default();
            b.add3(Reg::Rax, Reg::Rcx, Some(Reg::Rdx), 0);
            if labelled {
                let label = b.label();
                b.bind(label);
            }
            b.narrow(dst, bits);
            b.finish().unwrap().instructions().len() == 1
        };
        assert!(narrowed(Reg::Rax, 32, false));
        assert!(!narrowed(Reg::Rcx, 32, false));
        assert!(!narrowed(Reg::Rax, 16, false));
        assert!(!narrowed(Reg::Rax, 32, true));
    }

    #[test]
    fn omits_redundant_exit_narrow() {
        let mut builder = Assembler::default();
        builder.narrow(Reg::Rax, 8);
        builder.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
        builder.omit_redundant_exit_narrow();
        let program = builder.finish().unwrap();
        assert_eq!(
            program.instructions(),
            &[Inst::Move {
                dst: Reg::Rdi,
                src: Reg::Rax,
                width: RegisterWidth::Low32
            }]
        );
    }

    /// A zero-extended constant folds only where the sign-extended immediate
    /// means the same value.
    #[test]
    fn a_store_takes_the_place_of_its_constant_unless_a_jump_skips_it() {
        let address = Address {
            base: Reg::Rcx,
            index: None,
            scale: 0,
        };
        for skipped in [false, true] {
            let mut a = Assembler::default();
            let [head, store] = [a.label(), a.label()];
            a.bind(head);
            a.xor_self(Reg::Rdx);
            if skipped {
                a.bind(store);
            }
            let folded = a.fold_store_immediate(MemoryWidth::Byte, Reg::Rdx, address, 24);
            assert_eq!(folded, !skipped);
            assert_eq!(a.code.position(head), Some(0));
            assert_eq!(a.code.insts().len(), 1);
        }
    }

    #[test]
    fn folds_constant_when_immediate_matches() {
        let mut builder = Assembler::default();
        builder.mov_sext_imm32(Reg::Rcx, -4095);
        assert!(builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 64));
        builder.mov_imm32(Reg::Rcx, u32::MAX);
        assert!(!builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 64));
        assert!(builder.fold_alu_immediate(Alu::Compare, Reg::Rax, Reg::Rcx, 32));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::AluImmediate {
                    immediate: -4095,
                    bits: 64,
                    ..
                },
                Inst::AluImmediate {
                    immediate: -1,
                    bits: 32,
                    ..
                },
            ]
        ));
    }

    #[test]
    fn sign_bit_fold_keeps_needed_loads() {
        let mut builder = Assembler::default();
        builder.mov_imm32(Reg::Rcx, 1 << 31);
        assert!(!builder.fold_below_sign_bit(Reg::Rax, Reg::Rcx, 64));
        let compare = builder.label();
        builder.bind(compare);
        assert!(!builder.fold_below_sign_bit(Reg::Rax, Reg::Rcx, 32));
        assert!(matches!(
            builder.finish().unwrap().instructions(),
            [Inst::MoveImmediate32 { .. }]
        ));
    }

    #[test]
    fn zero_below_register_becomes_test() {
        let mut builder = Assembler::default();
        builder.xor_self(Reg::Rax);
        assert!(builder.fold_zero_below(Reg::Rax, Reg::R15, 64));
        builder.xor_self(Reg::Rax);
        assert!(!builder.fold_zero_below(Reg::Rax, Reg::Rax, 64));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.fold_zero_below(Reg::Rax, Reg::Rcx, 64));
        assert_eq!(
            builder.finish().unwrap().instructions(),
            &[
                Inst::Alu {
                    op: Alu::Test,
                    dst: Reg::R15,
                    src: Reg::R15,
                    bits: 64
                },
                Inst::XorSelf { dst: Reg::Rax },
            ]
        );
    }

    /// The flags of a whole word's sum do not describe its low half, so the
    /// 32-bit test of it stays.
    #[test]
    fn drops_test_of_flags_already_set() {
        let test = |reg, bits| Inst::Alu {
            op: Alu::Test,
            dst: reg,
            src: reg,
            bits,
        };
        let mut builder = Assembler::default();
        builder.alu_immediate(Alu::And, Reg::Rax, 1, 32);
        builder.store_slot(Reg::Rcx, FrameSlot::at(0));
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(builder.drop_zero_test(Reg::Rax, 64));
        builder.alu_immediate(Alu::Add, Reg::Rdx, 1, 64);
        builder.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 32);
        assert!(!builder.drop_zero_test(Reg::Rdx, 32));
        builder.alu_immediate(Alu::Subtract, Reg::Rsi, 1, 64);
        let at = builder.label();
        builder.bind(at);
        builder.alu(Alu::Test, Reg::Rsi, Reg::Rsi, 64);
        assert!(!builder.drop_zero_test(Reg::Rsi, 64));
        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 6);
        assert_eq!(program.instructions()[3], test(Reg::Rdx, 32));
        assert_eq!(program.instructions()[5], test(Reg::Rsi, 64));
    }

    /// A count taken down before a float is added is still known to be zero
    /// or not after it. An address written over the count is not the count.
    #[test]
    fn drops_test_past_what_leaves_the_flags() {
        for (address, dropped) in [(Reg::Rcx, true), (Reg::Rax, false)] {
            let mut builder = Assembler::default();
            builder.alu_immediate(Alu::Subtract, Reg::Rax, 1, 32);
            builder.push(Inst::Float {
                float: barb::float::Float {
                    format: barb::float::Format::Binary64,
                    operation: barb::float::Operation::Add,
                },
                dst: Reg::Xmm1,
                left: Reg::Xmm1,
                right: Some(Reg::Xmm0),
            });
            builder.push(Inst::Add3 {
                dst: address,
                base: Reg::Rdx,
                index: None,
                plus: 8,
                width: RegisterWidth::Word,
            });
            builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
            assert_eq!(builder.drop_zero_test(Reg::Rax, 32), dropped);
        }
    }

    /// A shift by a constant has set the flags a test would, as long as the
    /// test reads no more than it wrote.
    #[test]
    fn drops_test_after_shift() {
        let mut builder = Assembler::default();
        builder.shift(ShiftDirection::Right, Reg::Rax, 1, 64);
        assert_eq!(
            builder.nonzero_by_flags(Reg::Rax, 64),
            Some(Condition::NotEqual)
        );
        builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
        assert!(builder.drop_zero_test(Reg::Rax, 64));
        builder.shift(ShiftDirection::Right, Reg::Rcx, 3, 64);
        builder.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 32);
        assert!(!builder.drop_zero_test(Reg::Rcx, 32));
        assert_eq!(builder.finish().unwrap().instructions().len(), 3);
    }

    /// A zero extension to 8 or 16 bits and a move of the low 32 leave the
    /// flags of whatever came before, so the test after one stays and a
    /// branch tests the register; only a narrowing done by an `and` answers.
    #[test]
    fn keeps_test_after_narrowing_that_leaves_flags() {
        for bits in 0..=64 {
            let mut builder = Assembler::default();
            builder.alu_immediate(Alu::Add, Reg::Rax, 1, 64);
            builder.push(Inst::Narrow {
                dst: Reg::Rax,
                bits,
            });
            let masked = matches!(bits, 1..=7 | 9..=15 | 17..=31);
            assert_eq!(
                builder.nonzero_by_flags(Reg::Rax, 64),
                masked.then_some(Condition::NotEqual),
                "a branch after narrowing to {bits} bits"
            );
            builder.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
            assert_eq!(
                builder.drop_zero_test(Reg::Rax, 64),
                masked,
                "a test after narrowing to {bits} bits"
            );
        }
    }

    #[test]
    fn folds_constant_past_unrelated_spill() {
        let mut builder = Assembler::default();
        builder.push_imm8(1);
        builder.pop(Reg::R10);
        builder.store_slot(Reg::R14, FrameSlot::at(2));
        assert!(builder.fold_alu_immediate(Alu::Subtract, Reg::R14, Reg::R10, 64));
        builder.push_imm8(1);
        builder.pop(Reg::R10);
        builder.store_slot(Reg::R10, FrameSlot::at(3));
        assert!(!builder.fold_alu_immediate(Alu::Subtract, Reg::R14, Reg::R10, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::StoreFrame { src: Reg::R14, .. },
                Inst::AluImmediate {
                    op: Alu::Subtract,
                    immediate: 1,
                    ..
                },
                Inst::PushImmediate(1),
                Inst::Pop { dst: Reg::R10 },
                Inst::StoreFrame { src: Reg::R10, .. },
            ]
        ));
    }

    #[test]
    fn folds_a_multiplier_at_loop_entry() {
        let mut builder = Assembler::default();
        let entry = builder.label();
        builder.bind(entry);
        builder.mov_imm32(Reg::Rcx, 52_429);
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert_eq!(program.label_position(entry), 0);
        assert!(matches!(
            program.instructions(),
            [Inst::MultiplyImmediate {
                dst: Reg::Rax,
                src: Reg::Rdx,
                immediate: 52_429,
                ..
            }]
        ));
    }

    #[test]
    fn keeps_a_multiplier_a_jump_can_skip() {
        let mut builder = Assembler::default();
        let multiply = builder.label();
        builder.mov_imm32(Reg::Rcx, 52_429);
        builder.bind(multiply);
        assert!(!builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
    }

    #[test]
    fn multiply_uses_the_register_before_the_copy() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        builder.push_imm8(24);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::MultiplyImmediate {
                dst: Reg::Rax,
                src: Reg::Rdx,
                immediate: 24,
                ..
            }]
        ));
    }

    #[test]
    fn multiply_keeps_copy_where_a_jump_can_skip_it() {
        let mut builder = Assembler::default();
        let multiply = builder.label();
        builder.jump_if(Condition::Equal, multiply);
        builder.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        builder.bind(multiply);
        builder.push_imm8(24);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rax, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Jump { .. },
                Inst::Move { .. },
                Inst::MultiplyImmediate {
                    dst: Reg::Rax,
                    src: Reg::Rax,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn multiply_keeps_a_copy_out_of_an_xmm_register() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rsi, Reg::Xmm0, RegisterWidth::Word);
        builder.push_imm8(72);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_multiply_immediate(Reg::Rsi, Reg::Rcx, 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Move {
                    dst: Reg::Rsi,
                    src: Reg::Xmm0,
                    ..
                },
                Inst::MultiplyImmediate {
                    dst: Reg::Rsi,
                    src: Reg::Rsi,
                    immediate: 72,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn word_compare_reads_capacity_through_the_memory_operand() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 16);
        builder.add3(Reg::Rcx, Reg::Rsi, Some(Reg::Rdx), 0);
        assert!(builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::Add3 { dst: Reg::Rcx, .. },
                Inst::CompareMemory {
                    width: MemoryWidth::Word,
                    memory: Memory::At(
                        Address {
                            base: Reg::Rdi,
                            index: None,
                            ..
                        },
                        16
                    ),
                    against: Against::Left(Reg::Rcx),
                }
            ]
        ));
    }

    #[test]
    fn word_compare_keeps_read_if_address_changes() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 16);
        builder.add3(Reg::Rdi, Reg::Rsi, Some(Reg::Rdx), 0);
        assert!(!builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rdi), 64));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::Load { .. }, Inst::Add3 { .. }]
        ));
    }

    #[test]
    fn float_reads_loaded_operands_where_they_are() {
        let cell = IndexedAddress {
            base: Reg::Rdi,
            index: Reg::R9,
            scale: 3,
        };
        let mut builder = Assembler::default();
        builder.load_indexed(MemoryWidth::Word, Reg::Xmm1, cell, 24);
        builder.add3(Reg::R10, Reg::Rcx, None, 1);
        builder.load(MemoryWidth::Bits32, Reg::Xmm2, Reg::Rax, 8);
        let field = Address {
            base: Reg::Rax,
            index: None,
            scale: 0,
        };
        assert_eq!(builder.fold_float_load(Reg::Xmm2, 32), Some((field, 8)));
        let mul = barb::float::Float {
            format: barb::float::Format::Binary32,
            operation: barb::float::Operation::Mul,
        };
        builder.float_load(mul, Reg::Xmm2, Reg::Xmm0, field, 8);
        // Neither the sum nor the product touches `xmm1` or its address.
        let cell = Address {
            base: Reg::Rdi,
            index: Some(Reg::R9),
            scale: 3,
        };
        assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), Some((cell, 24)));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::Add3 { .. }, Inst::FloatLoad { .. }]
        ));
    }

    /// A load into `xmm1` from `rdi` indexed by `rsi`, then `between`.
    fn loaded_then(between: impl FnOnce(&mut Assembler)) -> Assembler {
        let cell = IndexedAddress {
            base: Reg::Rdi,
            index: Reg::Rsi,
            scale: 3,
        };
        let mut builder = Assembler::default();
        builder.load_indexed(MemoryWidth::Word, Reg::Xmm1, cell, 0);
        between(&mut builder);
        builder
    }

    #[test]
    fn float_keeps_a_load_whose_memory_or_address_may_change() {
        let kept: [fn(&mut Assembler); 5] = [
            |b| b.store(MemoryWidth::Word, Reg::Xmm0, Reg::Rdx, 0),
            |b| b.store_slot(Reg::Xmm0, FrameSlot::at(0)),
            |b| b.add3(Reg::Rdi, Reg::Rdx, None, 8),
            |b| b.load(MemoryWidth::Word, Reg::Rsi, Reg::Rdx, 0),
            |b| {
                let label = b.label();
                b.bind(label);
            },
        ];
        for between in kept {
            let mut builder = loaded_then(between);
            assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), None);
            assert!(matches!(
                builder.code.insts()[0],
                Inst::LoadIndexed { dst: Reg::Xmm1, .. }
            ));
        }
    }

    #[test]
    fn float_reaches_back_past_constants_added_to_its_address() {
        let mut builder = loaded_then(|b| {
            b.increment(Reg::Rsi);
            b.alu_immediate(Alu::Subtract, Reg::Rdi, 24, 64);
            b.add3(Reg::Rdi, Reg::Rdi, None, 4);
            b.alu_immediate(Alu::Add, Reg::Rax, 1, 32);
        });
        let cell = Address {
            base: Reg::Rdi,
            index: Some(Reg::Rsi),
            scale: 3,
        };
        // One more at eight bytes each, and a base 20 bytes lower.
        assert_eq!(builder.fold_float_load(Reg::Xmm1, 64), Some((cell, 12)));
        let mut narrow = loaded_then(|b| b.alu_immediate(Alu::Add, Reg::Rsi, 1, 32));
        assert_eq!(narrow.fold_float_load(Reg::Xmm1, 64), None);
        let mut far = loaded_then(|b| b.alu_immediate(Alu::Add, Reg::Rsi, i32::MAX, 64));
        assert_eq!(far.fold_float_load(Reg::Xmm1, 64), None);
    }

    #[test]
    fn float_keeps_a_load_something_else_reads_or_that_is_too_narrow() {
        let mut copied = loaded_then(|b| b.mov_reg(Reg::Xmm2, Reg::Xmm1, RegisterWidth::Word));
        assert_eq!(copied.fold_float_load(Reg::Xmm1, 64), None);
        let mut other = loaded_then(|_| {});
        assert_eq!(other.fold_float_load(Reg::Xmm2, 64), None);
        let mut narrow = Assembler::default();
        narrow.load(MemoryWidth::Bits32, Reg::Xmm1, Reg::Rdi, 0);
        assert_eq!(narrow.fold_float_load(Reg::Xmm1, 64), None);
        let mut far = loaded_then(|b| {
            for _ in 0..LOAD_REACH {
                b.add3(Reg::Rax, Reg::Rax, None, 1);
            }
        });
        assert_eq!(far.fold_float_load(Reg::Xmm1, 64), None);
    }

    #[test]
    fn word_compare_reads_count_through_the_memory_operand() {
        let mut builder = Assembler::default();
        builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 8);
        builder.alu_immediate(Alu::Compare, Reg::Rax, 1, 64);
        assert!(builder.fold_compared_immediate(Reg::Rax));
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [Inst::CompareMemory {
                memory: Memory::At(_, 8),
                against: Against::Immediate(1),
                ..
            }]
        ));
    }

    #[test]
    fn a_comparison_reads_a_narrow_number_only_against_one_as_narrow() {
        let against = |width, compared, bits| {
            let mut builder = Assembler::default();
            builder.load(width, Reg::Rax, Reg::Rdi, 0);
            builder.fold_compared_load(Reg::Rax, compared, bits)
        };
        let register = Against::Right(Reg::Rcx);
        assert!(against(MemoryWidth::Byte, register, 8));
        assert!(!against(MemoryWidth::Byte, register, 32));
        assert!(against(MemoryWidth::Bits32, register, 32));
        assert!(!against(MemoryWidth::Bits32, register, 64));
        assert!(!against(MemoryWidth::Word, register, 32));
        assert!(against(MemoryWidth::Byte, Against::Immediate(255), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(256), 64));
        assert!(!against(MemoryWidth::Byte, Against::Immediate(-1), 64));
        assert!(against(MemoryWidth::Bits32, Against::Immediate(-1), 32));
        assert!(!against(MemoryWidth::Bits32, Against::Immediate(-1), 64));
    }

    #[test]
    fn a_comparison_reads_a_spilled_number_from_its_slot() {
        for (bits, width) in [(8, MemoryWidth::Bits32), (64, MemoryWidth::Word)] {
            let mut builder = Assembler::default();
            builder.load_slot(Reg::Rax, FrameSlot::at(2));
            assert!(builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), bits));
            let compare = Inst::CompareMemory {
                width,
                memory: Memory::Frame(FrameSlot::at(2)),
                against: Against::Left(Reg::Rcx),
            };
            assert_eq!(builder.finish().unwrap().instructions(), [compare]);
        }
    }

    #[test]
    fn a_comparison_leaves_a_load_that_something_between_reads_or_memory_changes() {
        let loaded = |between: fn(&mut Assembler)| {
            let mut builder = Assembler::default();
            builder.load(MemoryWidth::Word, Reg::Rax, Reg::Rdi, 0);
            between(&mut builder);
            builder.fold_compared_load(Reg::Rax, Against::Left(Reg::Rcx), 64)
        };
        assert!(loaded(|b| b.load(MemoryWidth::Word, Reg::Rcx, Reg::Rsi, 0)));
        assert!(!loaded(|b| b.load(
            MemoryWidth::Word,
            Reg::Rcx,
            Reg::Rax,
            0
        )));
        assert!(!loaded(|b| b.add3(Reg::Rcx, Reg::Rsi, Some(Reg::Rax), 0)));
        assert!(!loaded(|b| b.add3(Reg::Rax, Reg::Rax, None, 1)));
        assert!(!loaded(|b| b.store(
            MemoryWidth::Word,
            Reg::Rcx,
            Reg::Rdi,
            0
        )));
        assert!(!loaded(|b| {
            let label = b.label();
            b.bind(label);
        }));
    }

    #[test]
    fn tail_rewrite_stops_at_label() {
        let mut builder = Assembler::default();
        builder.push_imm8(5);
        builder.pop(Reg::Rcx);
        assert!(builder.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 64));

        let inside = builder.label();
        builder.push_imm8(5);
        builder.bind(inside);
        builder.pop(Reg::Rcx);
        assert!(!builder.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 64));

        let after = builder.label();
        builder.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
        builder.bind(after);
        builder.narrow(Reg::Rax, 32);
        let program = builder.finish().unwrap();
        assert!(matches!(
            program.instructions(),
            [
                Inst::AluImmediate { immediate: 5, .. },
                Inst::PushImmediate(5),
                Inst::Pop { dst: Reg::Rcx },
                Inst::Alu { bits: 64, .. },
                Inst::Narrow { .. },
            ]
        ));
    }

    #[test]
    fn rejects_unencodable_frame_slot() {
        let mut builder = Assembler::default();
        builder.load_slot(Reg::Rax, FrameSlot::at(u32::MAX));
        let error = builder.finish().unwrap_err();
        assert!(error.contains("past the 4 GiB frame limit"), "{error}");
    }

    /// A copy that was not the last instruction, one of another register,
    /// one a jump may land after, and a width `test` has no short form for
    /// all stay.
    #[test]
    fn tests_low_bits_in_place_of_a_copy_only_narrowed() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::R9, Reg::Rdx, RegisterWidth::Word);
        assert!(builder.test_low_bits_of_copied(Reg::R9, 1));
        builder.mov_reg(Reg::R9, Reg::Rdx, RegisterWidth::Word);
        assert!(!builder.test_low_bits_of_copied(Reg::R8, 1));
        assert!(!builder.test_low_bits_of_copied(Reg::R9, 8));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.test_low_bits_of_copied(Reg::R9, 1));
        assert_eq!(
            builder.finish().unwrap().instructions(),
            &[
                Inst::TestLowBits {
                    src: Reg::Rdx,
                    bits: 1
                },
                Inst::Move {
                    dst: Reg::R9,
                    src: Reg::Rdx,
                    width: RegisterWidth::Word
                },
            ]
        );
    }

    /// A copy then a doubling is one `lea`; a doubling of another register,
    /// by more than one place, or after a label stays a shift.
    #[test]
    fn doubles_a_copy_as_one_address_sum() {
        let mut builder = Assembler::default();
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 1, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rsi, 1, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 2, 64);
        builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
        let after = builder.label();
        builder.bind(after);
        builder.shift(ShiftDirection::Left, Reg::Rdi, 1, 64);
        let shifts = builder
            .finish()
            .unwrap()
            .instructions()
            .iter()
            .filter(|inst| matches!(inst, Inst::Shift { .. }))
            .count();
        assert_eq!(shifts, 3);
    }

    /// A constant is summed in the address though the other operand was
    /// loaded after it, but not where a label comes between.
    #[test]
    fn sums_a_constant_written_before_a_reload() {
        for labelled in [false, true] {
            let mut builder = Assembler::default();
            builder.push_imm8(1);
            builder.pop(Reg::Rax);
            if labelled {
                let after = builder.label();
                builder.bind(after);
            }
            builder.load_slot(Reg::Rdi, FrameSlot::at(3));
            assert_eq!(
                builder.fold_add3(Reg::Rax, Reg::Rdi, Reg::Rax, 64),
                !labelled
            );
        }
    }

    /// A copy less a constant is one `lea`; a constant subtracted from
    /// another register, in fewer bits, or after a label stays a `sub`.
    #[test]
    fn subtracts_from_a_copy_as_one_address_sum() {
        let subtractions = |from, bits, labelled| {
            let mut builder = Assembler::default();
            builder.mov_reg(Reg::Rdi, Reg::R13, RegisterWidth::Word);
            if labelled {
                let after = builder.label();
                builder.bind(after);
            }
            builder.alu_immediate(Alu::Subtract, from, 1, bits);
            builder.subtract_from_copied(from);
            let code = builder.finish().unwrap();
            let insts = code.instructions().iter();
            insts
                .filter(|inst| matches!(inst, Inst::AluImmediate { .. }))
                .count()
        };
        assert_eq!(subtractions(Reg::Rdi, 64, false), 0);
        assert_eq!(subtractions(Reg::Rsi, 64, false), 1);
        assert_eq!(subtractions(Reg::Rdi, 32, false), 1);
        assert_eq!(subtractions(Reg::Rdi, 64, true), 1);
    }

    /// After `add` the carry says whether the sum is below what was added;
    /// a comparison with anything else, or after a label, is still written.
    #[test]
    fn reads_the_carry_of_a_sum_as_a_comparison() {
        let mut builder = Assembler::default();
        builder.alu(Alu::Add, Reg::R14, Reg::Rdi, 64);
        assert!(builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
        assert!(!builder.is_carry_of_sum(Reg::Rdi, Reg::R14, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rsi, 64));
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 32));
        let after = builder.label();
        builder.bind(after);
        assert!(!builder.is_carry_of_sum(Reg::R14, Reg::Rdi, 64));
    }
}
