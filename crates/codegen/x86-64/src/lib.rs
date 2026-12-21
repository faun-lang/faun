//! x86-64 code for a program, for any target whose processor runs it.
//!
//! Enter at [`select`], then [`generate`]. It knows nothing of an operating
//! system: a target passes its table of system routines, each a [`Body`]
//! that builds the routine where a program calls it, during selection, and
//! then a [`System`], which writes how a program starts and ends. Between the
//! two the target reads the [`Selection`]'s raw instructions to learn what
//! its start must do and what data it keeps. The target then chooses where
//! the code and the data go in an image.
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
mod vector_loops;

use faun_machine::ir::{DataId, FunctionId, Program, RegisterShifts, block};
use faun_machine::targets::{Instructions, Tuning};

pub use emitter::Emitter;
pub use encode::{encode, encode_at};
pub use faun_regalloc::registers::{BlockId, VReg};
pub use features::Level;
pub use machine::{
    Address, Allocated, Alu, Assembler, Bitwise, ByteVector, Condition, IndexedAddress, Inst,
    Lanes, MemoryWidth, Reg, RegisterWidth, ScanDirection, ShiftDirection,
};
pub use selected::{CALL_ABI, CALL_CLOBBERS, FramePointers};
pub use system::{
    Body, Builder, FMA, ProgramUses, Raw, Routines, Selection, System, fma_available,
};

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
        // `cvttss2si` and `cvttsd2si` with a 64-bit destination.
        truncates: true,
        // `roundss` and `roundsd` are SSE4.1's.
        integral: level.has_sse4_1(),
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
        software_division: false,
        joined_reads: WORD_BITS,
    }
}

/// The width of every class except a fixed one.
pub const WORD_BITS: u16 = 64;

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub level: Level,
    pub frame_pointers: FramePointers,
}

/// Selects `program`, building each system routine it calls from
/// `routines`. `program` must be one the target accepts, so `routines` has
/// each routine it calls.
///
/// # Errors
/// Reports code that cannot be selected, which is a compiler bug.
pub fn select(
    program: &Program,
    options: Options,
    routines: Routines,
) -> Result<Selection, String> {
    selected::select(program, options, routines)
}

/// The code of `selection`, which [`select`] made of `program`. The numbers
/// the code loads are added to its data.
///
/// # Errors
/// Reports code that cannot be placed, which is a compiler bug.
pub fn generate(
    program: &mut Program,
    selection: &Selection,
    options: Options,
    system: &mut dyn System,
) -> Result<Code, String> {
    generate_at(program, selection, options, system, 0)
}

/// [`generate`] for code whose first instruction is at `base` in the image,
/// so that tiny loops are placed by where they will sit in memory.
///
/// # Errors
/// As [`generate`].
pub fn generate_at(
    program: &mut Program,
    selection: &Selection,
    options: Options,
    system: &mut dyn System,
    base: usize,
) -> Result<Code, String> {
    let mut allocated = allocate(program, selection, options, system)?;
    allocated.place_constants(program);
    Ok(encode_at(&allocated, base))
}

/// The instructions of [`generate`], before they are bytes.
///
/// # Errors
/// As [`generate`].
pub fn allocate(
    program: &Program,
    selection: &Selection,
    options: Options,
    system: &mut dyn System,
) -> Result<Allocated, String> {
    selected::allocate(selection, program, options, system)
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
    /// Each run of instructions that source wrote at one line, in order.
    pub runs: Vec<Run>,
    /// What the program's data must start on, for the constants the code
    /// loads from it.
    pub data_alignment: usize,
}

/// The bytes of instructions one after another, and the line where source
/// wrote what they are for.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    pub from: usize,
    pub to: usize,
    pub site: faun_machine::ir::Site,
}

/// Four bytes to fill with the distance from their end to some data.
#[derive(Clone, Copy, Debug)]
pub struct Reloc {
    pub offset: usize,
    pub data: DataId,
}
