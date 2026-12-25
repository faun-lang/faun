//! The x86-64 targets, Linux and Windows, over one code generator.
//!
//! `selected` turns machine-IR regions into a verified SSA CFG, building each
//! system routine a program calls from the table its operating system has,
//! and allocates registers. `encode` alone lays the result out as bytes, in
//! which data addresses remain relocations. `linux` and `windows` hold what is
//! each system's own: its routines, how a program starts and ends, and the
//! image, where they fill those addresses in.

mod blocks;
mod encode;
mod features;
mod jumps;
mod linux;
mod machine;
mod remainders;
mod runs;
mod selected;
mod system;
mod vector_loops;
mod windows;

use encode::encode;
use faun_machine::ir::block::{Native, Placement};
use faun_machine::ir::byte_lanes::Batch;
use faun_machine::ir::natural::Heap;
use faun_machine::ir::{DataId, FunctionId, Program, RegisterShifts};
use faun_machine::platform::Fused;
use faun_machine::targets::{
    Accepted, CallAbi, ImageFile, Instructions, SymbolTable, Target, Tuning, find_routine,
};
use features::Level;
use selected::{FramePointers, select};
use system::{Selection, System};

/// An operating system that runs programs on an x86-64 processor of a level.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct X86_64 {
    system: OperatingSystem,
    level: Level,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OperatingSystem {
    Linux,
    Windows,
}

/// Linux at the default level, x86-64-v3. A processor older than that runs
/// an image built with `--level x86-64-v1`.
pub const X86_64_LINUX: X86_64 = X86_64 {
    system: OperatingSystem::Linux,
    level: Level::DEFAULT,
};

/// Windows at the default level, as [`X86_64_LINUX`].
pub const X86_64_WINDOWS: X86_64 = X86_64 {
    system: OperatingSystem::Windows,
    level: Level::DEFAULT,
};

const LINUX_LEVELS: [&dyn Target; 4] = [
    &X86_64_LINUX.at(Level::V1),
    &X86_64_LINUX.at(Level::V2),
    &X86_64_LINUX.at(Level::V3),
    &X86_64_LINUX.at(Level::V4),
];

const WINDOWS_LEVELS: [&dyn Target; 4] = [
    &X86_64_WINDOWS.at(Level::V1),
    &X86_64_WINDOWS.at(Level::V2),
    &X86_64_WINDOWS.at(Level::V3),
    &X86_64_WINDOWS.at(Level::V4),
];

/// The width of every class except a fixed one.
const WORD_BITS: u16 = 64;

impl X86_64 {
    const fn at(self, level: Level) -> Self {
        Self { level, ..self }
    }
}

/// The name, as `--help` shows the default target.
impl std::fmt::Debug for X86_64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl Target for X86_64 {
    fn call_abi(&self) -> CallAbi {
        selected::CALL_ABI
    }

    fn name(&self) -> &'static str {
        match self.system {
            OperatingSystem::Linux => "x86_64-linux",
            OperatingSystem::Windows => "x86_64-windows",
        }
    }

    fn title(&self) -> &'static str {
        match self.system {
            OperatingSystem::Linux => "Linux",
            OperatingSystem::Windows => "Windows",
        }
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        let routines = match self.system {
            OperatingSystem::Linux => linux::ROUTINES,
            OperatingSystem::Windows => windows::ROUTINES,
        };
        find_routine(routines, routine).is_some()
    }

    fn heap(&self) -> Heap {
        let first_bytes = 64 * 1024;
        match self.system {
            // A large block is a mapping of its own, grown by `mremap`.
            OperatingSystem::Linux => Heap::Mapped { first_bytes },
            OperatingSystem::Windows => Heap::Requested { first_bytes },
        }
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    /// Every x86-64 processor has SSE2, `cmov`, double-width `mul` and carry
    /// flags.
    fn instructions(&self) -> Instructions {
        Instructions {
            shifts: RegisterShifts::Supported,
            wide_product: true,
            digit_runs: true,
            swaps_bytes: true,
            select: true,
            frame_slots: true,
            floats: true,
            // Where FMA3 may be missing, a program that calls `fma` asks the
            // processor once as it starts, as Go's `math.FMA` does.
            fused: if self.level.has_fma() {
                Fused::Native
            } else {
                Fused::Detected
            },
            counts: self.level.counts(),
            blocks: match self.system {
                OperatingSystem::Linux => Native {
                    moves: Some(Placement::Shared),
                    searches: true,
                    remainders: self.level >= Level::V3,
                },
                OperatingSystem::Windows => Native::NOTHING,
            },
            // `cvttss2si` and `cvttsd2si` with a 64-bit destination.
            truncates: true,
            // `roundss` and `roundsd` are SSE4.1's.
            integral: self.level.has_sse4_1(),
        }
    }

    fn level(&self) -> Option<&'static str> {
        Some(self.level.name())
    }

    fn levels(&self) -> &'static [&'static dyn Target] {
        match self.system {
            OperatingSystem::Linux => &LINUX_LEVELS,
            OperatingSystem::Windows => &WINDOWS_LEVELS,
        }
    }

    /// Using `cmov` in the sieve cut mispredicted branches from 83,000 per
    /// million to 800 and reduced instructions by 0.3%.
    fn tuning(&self) -> Tuning {
        Tuning {
            packed_bytes: Some(match self.level {
                Level::V1 | Level::V2 => Batch::Eight,
                Level::V3 | Level::V4 => Batch::Sixteen,
            }),
            prefer_select: true,
            constant_division_bits: WORD_BITS,
            software_division: false,
            joined_reads: WORD_BITS,
            written_products: None,
        }
    }

    fn emit(&self, program: Accepted<'_>, symbols: SymbolTable) -> Result<Vec<u8>, String> {
        match self.system {
            OperatingSystem::Linux => linux::emit(program, self.level, symbols),
            OperatingSystem::Windows => windows::emit(program, self.level),
        }
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Executable(match self.system {
            OperatingSystem::Linux => "",
            OperatingSystem::Windows => ".exe",
        })
    }
}

#[derive(Clone, Copy, Debug)]
struct Options {
    level: Level,
    frame_pointers: FramePointers,
}

/// The code of `selection`, which [`select`] made of `program`, with its
/// first instruction at `base` in the image, so that tiny loops are placed by
/// where they will sit in memory. The numbers the code loads are added to the
/// program's data.
///
/// # Errors
/// Reports code that cannot be placed, which is a compiler bug.
fn generate(
    program: &mut Program,
    selection: &Selection,
    options: Options,
    system: &mut dyn System,
    base: usize,
) -> Result<Code, String> {
    let mut allocated = selected::allocate(selection, program, options, system)?;
    allocated.place_constants(program);
    Ok(encode(&allocated, base))
}

#[derive(Debug)]
struct Code {
    bytes: Vec<u8>,
    relocs: Vec<Reloc>,
    /// Each function and where it starts, in order.
    functions: Vec<(FunctionId, usize)>,
    /// Each run of instructions that source wrote at one line, in order.
    runs: Vec<Run>,
    /// What the program's data must start on, for the constants the code
    /// loads from it.
    data_alignment: usize,
}

/// The bytes of instructions one after another, and the line where source
/// wrote what they are for.
#[derive(Clone, Copy, Debug)]
struct Run {
    from: usize,
    to: usize,
    at: barb::places::SourceLine,
}

/// Four bytes to fill with the distance from their end to some data.
#[derive(Clone, Copy, Debug)]
struct Reloc {
    offset: usize,
    data: DataId,
}
