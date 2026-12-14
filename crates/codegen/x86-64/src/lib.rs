//! x86-64 code for a program, for any target whose processor runs it.
//!
//! Enter at [`generate`]. It knows nothing of an operating system: a target
//! passes a [`System`], which writes how a program starts, ends and asks for
//! anything, and then chooses where the code and the data go in an image.
//!
//! `selected` turns machine-IR regions into a verified SSA CFG and allocates
//! registers, planning transfers through `parallel_copy`. Copies and spills
//! preserve low-word bit patterns across the integer and XMM banks. `encode`
//! alone lays the result out as bytes. Data addresses remain [`Reloc`]s until
//! the target fills them in.

mod blocks;
mod emitter;
mod encode;
mod features;
mod jumps;
mod machine;
mod parallel_copy;
mod runs;
mod selected;
mod system;
#[cfg(test)]
mod tests;

use faun_machine::ir::{DataId, FunctionId, Program, RegisterShifts, block};
use faun_machine::targets::{Instructions, Tuning};

pub use emitter::Emitter;
pub use encode::encode;
pub use features::fma_slot;
pub use machine::{
    Address, Allocated, Alu, Assembler, Condition, IndexedAddress, Inst, MemoryWidth, Reg,
    RegisterWidth, ScanDirection, ShiftDirection,
};
pub use selected::{CALL_ABI, FramePointers};
pub use system::{Operation, ProgramUses, System};

/// Both x86-64 hosts have SSE2, `cmov`, double-width `mul` and carry flags.
/// Each host decides how to handle block moves.
///
/// FMA3 is past the baseline, so a program asks the processor once as it
/// starts, as Go's `math.FMA` does.
pub const INSTRUCTIONS: Instructions = Instructions {
    shifts: RegisterShifts::Supported,
    wide_product: true,
    digit_runs: true,
    select: true,
    floats: true,
    fused: faun_machine::platform::Fused::Detected,
    counts: counts(),
    blocks: block::Native::Nothing,
};

/// Using `cmov` in the sieve cut mispredicted branches from 83,000 per
/// million to 800 and reduced instructions by 0.3%.
pub const TUNING: Tuning = Tuning {
    prefer_select: true,
    reuse_quotient: true,
    constant_division_bits: WORD_BITS,
};

/// The width of every class except a fixed one.
pub const WORD_BITS: u16 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Extensions {
    /// Where unset, a count of ones uses Hacker's Delight's count, as rustc
    /// does for `count_ones` at the baseline.
    ///
    /// `lzcnt` and `tzcnt` would make the counts of zeros a jump shorter.
    pub(crate) popcnt: bool,
}

/// Images use the baseline alone, so they run on every x86-64 processor, as
/// rustc's do by default.
pub(crate) const EXTENSIONS: Extensions = Extensions { popcnt: false };

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub frame_pointers: FramePointers,
}

/// Whether the generator has an operation of its own for `routine`, which its
/// [`System`] performs.
#[must_use]
pub fn performs(routine: &str) -> bool {
    <selected::Opcode as selected::Described>::performing(routine).is_some()
}

/// `program` must be one the target accepts.
///
/// # Errors
/// Reports code that cannot be selected or placed, which is a compiler bug.
pub fn generate(
    program: &Program,
    options: Options,
    system: &mut dyn System,
) -> Result<Code, String> {
    Ok(encode(&allocate(program, options, system)?))
}

/// The instructions of [`generate`], before they are bytes.
///
/// # Errors
/// As [`generate`].
pub fn allocate(
    program: &Program,
    options: Options,
    system: &mut dyn System,
) -> Result<Allocated, String> {
    selected::allocate(program, options, system)
}

/// A count of ones needs `popcnt`, which is past the baseline, but the
/// counts of zeros use `bsf` and `bsr`, with a jump for zero.
#[must_use]
pub const fn counts() -> barb::Counts {
    let zeros = barb::Counts::NONE
        .with(barb::Count::TrailingZeros)
        .with(barb::Count::LeadingZeros);
    if EXTENSIONS.popcnt {
        zeros.with(barb::Count::Ones)
    } else {
        zeros
    }
}

#[derive(Debug)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub relocs: Vec<Reloc>,
    /// Each function and where it starts, in order.
    pub functions: Vec<(FunctionId, usize)>,
}

/// Four bytes to fill with the distance from their end to some data.
#[derive(Clone, Copy, Debug)]
pub struct Reloc {
    pub offset: usize,
    pub data: DataId,
}
