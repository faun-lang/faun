//! What a program may assume of the processor, by level, and what it asks
//! as it starts: whether it has FMA3.

use faun_machine::ir::DataId;

use crate::emitter::Emitter;
use crate::machine::{Alu, Condition, MemoryWidth, Reg, RegisterWidth};

/// A microarchitecture level of the x86-64 psABI.
///
/// A level is what an image may use without asking. It changes how fast a
/// program runs, never what it computes, and an image built for one runs
/// only on processors that have it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    /// The baseline every x86-64 processor has, as rustc's images assume.
    V1,
    /// Adds `popcnt` among what the compiler uses.
    V2,
    /// Adds BMI2 for constant rotations and FMA3, so `fma` is one instruction with no question at start.
    /// The default. Intel's processors have it from Haswell (2013) and
    /// AMD's from Excavator (2015), though not some later Pentiums,
    /// Celerons and Atoms.
    #[default]
    V3,
    /// AVX-512, which the compiler does not use yet.
    V4,
}

impl Level {
    #[cfg(test)]
    pub(crate) const ALL: [Self; 4] = [Self::V1, Self::V2, Self::V3, Self::V4];

    /// The level an image is built for unless `--level` names another.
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

    /// The bits it counts. A count of ones needs `popcnt`; below `V2` it is
    /// Hacker's Delight's count, as rustc does for `count_ones` at the
    /// baseline.
    ///
    /// The counts of zeros use `bsf` and `bsr`, with a jump for zero;
    /// `lzcnt` and `tzcnt` would make them a jump shorter.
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

/// CPUID leaf 1 sets ECX bit 12 for FMA3 and bit 27 where the system lets
/// a program read XCR0.
const FMA_AND_OSXSAVE: i32 = (1 << 12) | (1 << 27);
/// XCR0 bits 1 and 2: the system saves the XMM and YMM registers, without
/// which a VEX instruction faults.
const XMM_AND_YMM: i32 = 0b110;

/// Writes one to `slot` where the processor has FMA3 and the system keeps
/// its registers. This runs before the system's own start, while nothing is
/// live; `rbx` is the system's, and CPUID writes it.
pub(crate) fn detect_fma(out: &mut Emitter, slot: DataId) {
    out.forget_all();
    let done = out.asm.label();
    out.asm.mov_reg(Reg::R8, Reg::Rbx, RegisterWidth::Word);
    out.materialize(Reg::Rax, 1);
    out.asm.cpuid();
    out.asm.mov_reg(Reg::Rbx, Reg::R8, RegisterWidth::Word);
    out.asm
        .alu_immediate(Alu::And, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    out.asm.jump_if(Condition::NotEqual, done);
    out.asm.xor_self(Reg::Rcx);
    out.asm.xgetbv();
    out.asm.alu_immediate(Alu::And, Reg::Rax, XMM_AND_YMM, 32);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rax, XMM_AND_YMM, 32);
    out.asm.jump_if(Condition::NotEqual, done);
    out.asm.load_data_address(Reg::Rcx, slot);
    out.asm.mov_imm32(Reg::Rax, 1);
    out.asm.store(MemoryWidth::Byte, Reg::Rax, Reg::Rcx, 0);
    out.asm.bind(done);
    out.forget_all();
}
