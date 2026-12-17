//! x86-64 code for a program, for any target whose processor runs it.
//!
//! Enter at [`generate`]. It knows nothing of an operating system: a target
//! passes a [`System`], which writes how a program starts and ends, and its
//! table of system routines, each a [`Routine`] whose body is written where a
//! program calls it. The target then chooses where the code and the data go
//! in an image.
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
pub use encode::{encode, encode_at};
pub use features::{Level, fma_slot};
pub use machine::{
    Address, Allocated, Alu, Assembler, Bitwise, Condition, IndexedAddress, Inst, MemoryWidth, Reg,
    RegisterWidth, ScanDirection, ShiftDirection,
};
pub use selected::{CALL_ABI, CALL_CLOBBERS, FramePointers};
pub use system::{Body, Effect, Plan, ProgramUses, Routine, Site, System};

/// Both x86-64 hosts have SSE2, `cmov`, double-width `mul` and carry flags.
/// Each host decides how to handle block moves.
///
/// Below [`Level::V3`] FMA3 may be missing, so a program that calls `fma`
/// asks the processor once as it starts, as Go's `math.FMA` does.
#[must_use]
pub const fn instructions(level: Level) -> Instructions {
    Instructions {
        shifts: RegisterShifts::Supported,
        wide_product: true,
        digit_runs: true,
        select: true,
        floats: true,
        fused: if level.has_fma() {
            faun_machine::platform::Fused::Native
        } else {
            faun_machine::platform::Fused::Detected
        },
        counts: counts(level),
        blocks: block::Native::Nothing,
    }
}

/// Using `cmov` in the sieve cut mispredicted branches from 83,000 per
/// million to 800 and reduced instructions by 0.3%.
#[must_use]
pub const fn tuning(level: Level) -> Tuning {
    use faun_machine::ir::byte_lanes::Batch;
    Tuning {
        packed_bytes: Some(match level {
            Level::V1 | Level::V2 => Batch::Eight,
            Level::V3 | Level::V4 => Batch::Sixteen,
        }),
        prefer_select: true,
        reuse_quotient: true,
        constant_division_bits: WORD_BITS,
    }
}

/// The width of every class except a fixed one.
pub const WORD_BITS: u16 = 64;

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub level: Level,
    pub frame_pointers: FramePointers,
}

/// What a target performs its system routines with: each routine's name,
/// in the target's Faun package or as the compiler calls it, and how.
pub type Routines<S> = &'static [(&'static str, Routine<S>)];

/// `program` must be one the target accepts, so `routines` performs each
/// routine it calls. The numbers the code loads are added to its data.
///
/// # Errors
/// Reports code that cannot be selected or placed, which is a compiler bug.
pub fn generate<S: System>(
    program: &mut Program,
    options: Options,
    system: &mut S,
    routines: Routines<S>,
) -> Result<Code, String> {
    generate_at(program, options, system, routines, 0)
}

/// [`generate`] for code whose first instruction is at `base` in the image,
/// so that tiny loops are placed by where they will sit in memory.
///
/// # Errors
/// As [`generate`].
pub fn generate_at<S: System>(
    program: &mut Program,
    options: Options,
    system: &mut S,
    routines: Routines<S>,
    base: usize,
) -> Result<Code, String> {
    let mut allocated = allocate(program, options, system, routines)?;
    allocated.place_constants(program);
    Ok(encode_at(&allocated, base))
}

/// The instructions of [`generate`], before they are bytes.
///
/// # Errors
/// As [`generate`].
pub fn allocate<S: System>(
    program: &Program,
    options: Options,
    system: &mut S,
    routines: Routines<S>,
) -> Result<Allocated, String> {
    let plans: Vec<_> = routines
        .iter()
        .map(|(name, routine)| (*name, &routine.plan))
        .collect();
    let mut bound = system::Bound { system, routines };
    selected::allocate(program, options, &plans, &mut bound)
}

/// A count of ones needs `popcnt`, from [`Level::V2`].
///
/// The counts of zeros use `bsf` and `bsr`, with a jump for zero. Below
/// `V2` a count of ones uses Hacker's Delight's count, as rustc does for
/// `count_ones` at the baseline; `lzcnt` and `tzcnt` would make the counts
/// of zeros a jump shorter.
#[must_use]
pub const fn counts(level: Level) -> barb::Counts {
    let zeros = barb::Counts::NONE
        .with(barb::Count::TrailingZeros)
        .with(barb::Count::LeadingZeros);
    if level.has_popcnt() {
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
    /// What the program's data must start on, for the constants the code
    /// loads from it.
    pub data_alignment: usize,
}

/// Four bytes to fill with the distance from their end to some data.
#[derive(Clone, Copy, Debug)]
pub struct Reloc {
    pub offset: usize,
    pub data: DataId,
}
