//! The x86-64 instructions that the encoder can write.
//!
//! Lowering writes them with [`Assembler`], after register allocation. They
//! name real registers, but labels, frame slots and data get their addresses
//! only when [`crate::encode`] writes the bytes.

mod allocated;
mod assembler;
mod contents;
mod effects;

pub(crate) use allocated::{Allocated, Constants};
pub(crate) use assembler::{Assembler, Runs};

use faun_machine::ir::DataId;
use faun_machine::targets::jumps::{Flow, Transfer};
pub(crate) use faun_regalloc::selection::Bitwise;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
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
    /// `adc`, which also adds the carry flag.
    AddCarry,
    /// `sbb`, which also subtracts the carry flag.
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

    /// The narrower width that holds `value`.
    fn holding(value: u64) -> Self {
        if u32::try_from(value).is_ok() {
            Self::Low32
        } else {
            Self::Word
        }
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

/// An instruction that writes `rcx` bytes, starting at `rdi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StringMove {
    /// `rep movsb`, which copies the bytes from `rsi`.
    Copy,
    /// `rep stosb`, which writes `al` to each byte.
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
    /// Returns the displacement with which this address reaches the same memory
    /// after the constants in `added` were added to registers. After
    /// `add rcx, 8`, `[rcx]` becomes `[rcx - 8]`.
    fn after_adding(self, added: &[(Reg, i32)], displacement: i32) -> Option<i32> {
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

impl Memory {
    /// Returns how to reach the same memory after the constants in `added` were
    /// added to registers. After `add rcx, 8`, `[rcx]` becomes `[rcx - 8]`.
    fn after_adding(self, added: &[(Reg, i32)]) -> Option<Self> {
        match self {
            Self::At(address, displacement) => {
                let displacement = address.after_adding(added, displacement)?;
                Some(Self::At(address, displacement))
            }
            Self::Frame(_) => {
                let moved = added.iter().any(|&(reg, _)| reg == Reg::Rsp);
                (!moved).then_some(self)
            }
        }
    }
}

/// The other operand of a comparison with a number in memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Against {
    /// The register is the left operand.
    Left(Reg),
    /// The register is the right operand.
    Right(Reg),
    /// The immediate is the right operand.
    Immediate(i32),
}

pub(crate) use faun_machine::targets::code::Label;

/// A slot has eight bytes.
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
    /// Stores `dst`.
    StoreFloats(IndexedAddress, i32),
    Broadcast(barb::float::Format),
    Float(barb::float::Float, Reg),
    LoadWide(IndexedAddress, i32),
    /// Stores the low byte of each 16-bit lane of `dst`, and overwrites `dst`.
    StoreWide(IndexedAddress, i32),
    ShiftWide(faun_machine::ir::Direction, u8),
    Zero,
    Extend,
    /// An operation on 16 lanes of 16 bits if `wide`, and otherwise on 8.
    Words {
        op: Words,
        wide: bool,
    },
    /// Copies the low 16 bits of a general register to each lane.
    BroadcastWords {
        wide: bool,
    },
    Shift(faun_machine::ir::Direction, u8),
    Pack,
    /// An operation on each lane of this register and `src`, 256 bits wide.
    Joined(Joined, Reg),
    /// Shifts each lane of `src`, 256 bits wide.
    ShiftLanes {
        direction: faun_machine::ir::Direction,
        bits: LaneBits,
        by: u8,
    },
    /// Copies the upper 128 bits of `src` to the lower half of `dst`, and
    /// clears the upper half.
    UpperHalf,
    /// Copies the low 128 bits of `src` with their two 64-bit halves
    /// exchanged.
    SwapWords,
}

/// An operation on two vectors of 256 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Joined {
    /// Adds 32-bit lanes.
    Add32,
    /// Adds 64-bit lanes.
    Add64,
    /// Multiplies signed 16-bit lanes and adds each two neighbouring products
    /// into a 32-bit lane (`vpmaddwd`).
    PairProducts,
    /// The smaller of each two unsigned 16-bit lanes.
    Least,
    /// The larger of each two unsigned 16-bit lanes.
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

/// An operation on each 16-bit lane of `dst` and `src`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Words {
    Copy,
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    /// All ones if the lane of `dst` is greater as a signed number, and
    /// otherwise zero.
    More,
}

/// A comparison of two floats. A NaN is not above anything, and nothing is
/// above a NaN.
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

/// The number of bytes in a vector. Sixteen fit in an `xmm` register and need
/// only SSE2, which every level has. Thirty-two fit in a `ymm` register and
/// need AVX2.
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

/// A half of an `xmm` register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Half {
    Low,
    High,
}

/// An instruction on a vector of bytes. With sixteen lanes, `dst` must be the
/// same register as `left`, because the SSE2 instructions overwrite their left
/// operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteVector {
    /// Copies the low byte of the general register `src` to every byte.
    Broadcast {
        dst: Reg,
        src: Reg,
    },
    /// If `aligned`, the address must be a multiple of the vector's width.
    Load {
        dst: Reg,
        base: Reg,
        offset: i32,
        aligned: bool,
    },
    Store {
        src: Reg,
        base: Reg,
    },
    Copy {
        dst: Reg,
        src: Reg,
    },
    /// Sets each byte to all ones if the bytes of `left` and `right` are
    /// equal, and otherwise to zero.
    Equal {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// Sets each byte to the larger one, as unsigned numbers.
    Max {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// Sets each byte to the smaller one, as unsigned numbers.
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
    Xor {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// Multiplies a half of `left` by a half of `right` as polynomials over
    /// bits. Only with sixteen lanes, and only on a processor that has PCLMUL,
    /// which no level promises.
    CarrylessProduct {
        dst: Reg,
        left: Reg,
        right: Reg,
        halves: [Half; 2],
    },
    /// Collects the high bit of each byte of `src` in the general register
    /// `dst`. The first byte gives the lowest bit.
    MoveMask {
        dst: Reg,
        src: Reg,
    },
    /// `vzeroupper`. A routine that wrote a `ymm` register ends with this,
    /// because SSE instructions are slow while the upper halves are in use.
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
            | Self::Or { dst, left, right }
            | Self::Xor { dst, left, right } => {
                dst.is_xmm()
                    && left.is_xmm()
                    && right.is_xmm()
                    && (lanes == Lanes::ThirtyTwo || dst == left)
            }
            Self::CarrylessProduct {
                dst, left, right, ..
            } => dst.is_xmm() && right.is_xmm() && dst == left && lanes == Lanes::Sixteen,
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
    /// `xchg` of two 64-bit registers.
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
        /// The index is shifted left by this many bits, from zero to three.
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
    /// For a word, the processor extends the sign of the immediate to 64 bits.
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
    /// Sets the flags as a `Narrow` to `bits` would, without writing a
    /// register. `bits` is at most seven.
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
    /// Shifts 64 bits by the count in `cl`.
    ShiftByCount {
        direction: ShiftDirection,
        dst: Reg,
    },
    /// `shlx` or `shrx` from BMI2, on 64 bits. These leave the flags alone.
    ShiftAnywhere {
        direction: ShiftDirection,
        dst: Reg,
        src: Reg,
        count: Reg,
    },
    /// Rotates by the count in `cl` if `by` is `None`. A number of 8 or 16
    /// bits must already have zeros above it.
    RotateLeft {
        dst: Reg,
        src: Reg,
        bits: u16,
        by: Option<u8>,
    },
    /// If `src` is zero, this sets the zero flag and `dst` keeps its old value,
    /// so the code after it has to test the flag.
    BitScan {
        direction: ScanDirection,
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// `popcnt`, which needs [`crate::features::Level::V2`].
    PopCount {
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// `bswap`, which reverses the bytes of `dst`.
    SwapBytes {
        dst: Reg,
        width: RegisterWidth,
    },
    /// `imul`, which gives the low 64 bits of the product. They are the same
    /// for signed and unsigned numbers.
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
    /// `dst = src * times + plus`, as one `lea`, which leaves the flags alone.
    /// `times` has to be three, five or nine.
    Scale {
        dst: Reg,
        src: Reg,
        times: u8,
        plus: i32,
        bits: u16,
    },
    /// `dst = base + index + plus`, as one `lea`, which leaves the flags
    /// alone.
    Add3 {
        dst: Reg,
        base: Reg,
        index: Option<Reg>,
        plus: i32,
        width: RegisterWidth,
    },
    /// `Add3` with a scaled index.
    ScaledAdd {
        dst: Reg,
        address: IndexedAddress,
        plus: i32,
        width: RegisterWidth,
    },
    /// Divides the number with its high half in `rdx` and its low half in
    /// `rax`. The quotient goes to `rax` and the remainder to `rdx`.
    Divide {
        divisor: Reg,
        width: RegisterWidth,
    },
    /// `inc`, which leaves the carry flag alone. A loop over the digits of a
    /// big number can count with it and still pass a carry to the next digit.
    Increment {
        dst: Reg,
    },
    /// Multiplies `rax` by `rcx`. The high word of the product goes to `rdx`
    /// and the low word to `rax`.
    MultiplyWide,
    /// Sets `dst` to the high word of the product of `rdx` and `src`, using
    /// `mulx` from BMI2.
    HighProduct {
        dst: Reg,
        src: Reg,
    },
    FloatCompare {
        left: Reg,
        right: Reg,
        bits: u16,
    },
    /// A fused multiply-add adds the product of `left` and `right` to `dst`.
    /// Below V3, a binary operation needs `dst` to be the same register as
    /// `left`.
    Float {
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        right: Option<Reg>,
    },
    /// `cvttss2si` or `cvttsd2si`, which rounds a float toward zero and writes
    /// the 64-bit integer.
    Truncate {
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    /// `cvtsi2ss` or `cvtsi2sd`, which converts a 64-bit integer to a float.
    /// It leaves the upper lanes of `dst` alone.
    FloatOfWhole {
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    /// `andps`, `orps` or `xorps` on the whole vector register.
    FloatBits {
        op: Bitwise,
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// `vcmpss` or `vcmpsd`, which sets `dst` to all ones if the test is true,
    /// and otherwise to zero.
    FloatMask {
        test: FloatTest,
        dst: Reg,
        left: Reg,
        right: Reg,
        bits: u16,
    },
    /// `vblendvps` or `vblendvpd`, which copies `then` if `mask` is all ones,
    /// and `otherwise` if it is zero.
    FloatBlend {
        dst: Reg,
        mask: Reg,
        then: Reg,
        otherwise: Reg,
        bits: u16,
    },
    /// Loads `value` from the program's data and clears the rest of the vector
    /// register. This is `movss` if the value fits 32 bits, and otherwise
    /// `movsd`.
    LoadConstant {
        dst: Reg,
        value: u64,
    },
    /// A binary operation whose right operand is `value`, in the program's
    /// data.
    FloatWithConstant {
        left: Reg,
        float: barb::float::Float,
        dst: Reg,
        value: u64,
    },
    /// [`Self::FloatCompare`] of `left` with `value`, in the program's data.
    FloatCompareConstant {
        left: Reg,
        value: u64,
        bits: u16,
    },
    /// [`Self::Float`] with its last operand in memory. That is the only
    /// operand of a square root, whose `left` has to be `dst`.
    FloatLoad {
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        address: Address,
        displacement: i32,
    },
    /// [`Self::FloatCompare`] of `left` with a float in memory.
    FloatCompareLoad {
        left: Reg,
        address: Address,
        displacement: i32,
        bits: u16,
    },
    Syscall,
    /// Loads the word at this displacement in the thread's own block, which
    /// `fs` points to.
    LoadThread {
        dst: Reg,
        displacement: i32,
    },
    /// Loads the word at `base`, which another thread may write.
    ///
    /// A [`Self::Load`] can be folded into a later instruction, and would then
    /// read the word after any loads in between. This one stays in order.
    LoadShared {
        dst: Reg,
        base: Reg,
    },
    /// Exchanges `with` and the word at `base` in one atomic step. Loads and
    /// stores before it finish first, and those after it start later.
    ExchangeMemory {
        base: Reg,
        with: Reg,
    },
    /// Reads leaf `eax` of the processor information into `eax`, `ebx`, `ecx`
    /// and `edx`.
    Cpuid,
    /// Reads the extended control register numbered `ecx` into `edx` and
    /// `eax`.
    Xgetbv,
    RepeatString(StringMove),
    /// `hlt`. A user program is not allowed to run it, so the kernel ends the
    /// program with `SIGSEGV`.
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
    /// `cmov`, which copies `src` to `dst` if `condition` holds.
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
    /// Calls code from outside the program with the C calling convention.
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
    /// Whether each operand is a general or a vector register as the
    /// instruction needs. The encoder writes only the low bits of a register
    /// number, so `xmm1` in place of `rcx` would become `rcx`.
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

/// The instruction that clears the high bits of a register. The encoder and
/// the folds both use this, because some of the instructions set the flags and
/// others do not.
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
    /// If `bits` is over 64, which [`Allocated`] never contains.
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

    /// Whether the flags are `NotEqual` after this exactly if the result is not
    /// zero. They are after `Clear` and `Shifts` too, but no program has needed
    /// that.
    pub(crate) const fn sets_flags(self) -> bool {
        matches!(self, Self::And(_))
    }
}
