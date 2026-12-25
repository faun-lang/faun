//! The instructions that a program may use, and the check for FMA3 that it
//! makes as it starts.

use faun_machine::ir::DataId;

use crate::machine::Assembler;
use crate::machine::{Alu, Condition, MemoryWidth, Reg};

/// A microarchitecture level of the x86-64 psABI.
///
/// An image uses the instructions of its level without a check, so it only
/// runs on processors that have them. The level can make a program faster, but
/// the results are the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    /// What every x86-64 processor has. This is also rustc's default.
    V1,
    /// Adds `popcnt`, and `roundss` and `roundsd` from SSE4.1. The compiler
    /// doesn't use the rest.
    V2,
    /// Adds AVX2, BMI2 and FMA3. This is the default.
    ///
    /// Intel's processors have it since Haswell (2013) and AMD's since
    /// Excavator (2015), except some later Pentiums, Celerons and Atoms.
    V3,
    /// Adds AVX-512, which the compiler does not use yet.
    V4,
}

impl Level {
    #[cfg(test)]
    pub(crate) const ALL: [Self; 4] = [Self::V1, Self::V2, Self::V3, Self::V4];

    /// The level if the command has no `--level`.
    pub(crate) const DEFAULT: Self = Self::V3;

    /// The psABI's name for the level.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::V1 => "x86-64-v1",
            Self::V2 => "x86-64-v2",
            Self::V3 => "x86-64-v3",
            Self::V4 => "x86-64-v4",
        }
    }

    /// The bit counts that have an instruction.
    ///
    /// Without `popcnt`, the compiler counts ones with shifts and masks. Zeros
    /// are counted by `bsf` and `bsr`, which need a jump for a number that is
    /// zero. `tzcnt` and `lzcnt` would not.
    pub(crate) const fn counts(self) -> barb::Counts {
        match self {
            Self::V1 => barb::Counts::NONE
                .with(barb::Count::TrailingZeros)
                .with(barb::Count::LeadingZeros),
            Self::V2 | Self::V3 | Self::V4 => barb::Counts::ALL,
        }
    }

    pub(crate) const fn has_sse4_1(self) -> bool {
        !matches!(self, Self::V1)
    }

    pub(crate) const fn has_fma(self) -> bool {
        matches!(self, Self::V3 | Self::V4)
    }
}

/// The bit that `cpuid` leaf 1 sets in `ecx` if the processor has PCLMUL.
const PCLMUL: i32 = 1 << 1;

/// Writes code that sets the byte at `slot` to one if the processor has
/// carryless products. It runs first, so it may overwrite any register.
pub(crate) fn detect_carryless(asm: &mut Assembler, slot: DataId) {
    let done = asm.label();
    asm.materialize(Reg::Rax, 1);
    asm.cpuid();
    asm.alu_immediate(Alu::And, Reg::Rcx, PCLMUL, 32);
    asm.jump_if(Condition::Equal, done);
    set(asm, slot);
    asm.bind(done);
}

fn set(asm: &mut Assembler, slot: DataId) {
    asm.load_data_address(Reg::Rcx, slot);
    asm.mov_imm32(Reg::Rax, 1);
    asm.store(MemoryWidth::Byte, Reg::Rax, Reg::Rcx, 0);
}

/// The bits that `cpuid` leaf 1 sets in `ecx` if the processor has FMA3 and if
/// a program can use `xgetbv`.
const FMA_AND_OSXSAVE: i32 = (1 << 12) | (1 << 27);
/// The bits that `xgetbv` returns if the system saves the XMM and YMM
/// registers. If it doesn't, an FMA3 instruction faults.
const XMM_AND_YMM: i32 = 0b110;

/// Writes code that sets the byte at `slot` to one if the program can use
/// FMA3. It runs first, so it may overwrite any register.
pub(crate) fn detect_fma(asm: &mut Assembler, slot: DataId) {
    let done = asm.label();
    asm.materialize(Reg::Rax, 1);
    asm.cpuid();
    asm.alu_immediate(Alu::And, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    asm.jump_if(Condition::NotEqual, done);
    asm.xor_self(Reg::Rcx);
    asm.xgetbv();
    asm.alu_immediate(Alu::And, Reg::Rax, XMM_AND_YMM, 32);
    asm.alu_immediate(Alu::Compare, Reg::Rax, XMM_AND_YMM, 32);
    asm.jump_if(Condition::NotEqual, done);
    set(asm, slot);
    asm.bind(done);
}
