//! The x86-64 Linux backend reads the machine IR every target shares, as
//! `faun-core` lowers and legalizes it.
//!
//! It keeps its own instruction selection, register allocator and ELF
//! emitter. `selected` turns machine-IR regions into a verified SSA CFG and
//! allocates registers, planning transfers through `parallel_copy`. Copies
//! and spills preserve low-word bit patterns across the integer and XMM
//! banks. `encode` alone lays the result out as bytes. Data addresses remain
//! `Reloc`s until `elf` chooses the image layout and fills them in.

mod elf;
mod encode;
mod jumps;
mod machine;
mod parallel_copy;
mod runs;
mod selected;
#[cfg(test)]
mod tests;

use std::io;
use std::path::{Path, PathBuf};

use faun_core::ir::{DataId, FunctionId, Program};
use faun_core::targets::{Favour, LINUX, SymbolTable, Target, startup_parameters, write_image};

/// The width of every class except a fixed one.
pub(crate) const WORD_BITS: u16 = 64;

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

/// One per System V integer argument register.
const ARG_COUNT: usize = 6;

const ROUTINES: [&str; LINUX.len() + 2] = {
    let mut routines = [""; LINUX.len() + 2];
    let mut at = 0;
    while at < LINUX.len() {
        routines[at] = LINUX[at];
        at += 1;
    }
    routines[at] = "nogfx_probe!";
    routines[at + 1] = "nogfx_submit_probe!";
    routines
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86_64Linux;

impl Target for X86_64Linux {
    fn name(&self) -> &'static str {
        "x86_64-linux"
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    fn provides(&self) -> &'static [&'static str] {
        &ROUTINES
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    /// SSE2 is part of x86-64, so every processor has scalar binary32 and
    /// binary64 arithmetic, and a process starts with rounding to
    /// nearest-even and exceptions masked.
    fn floats(&self) -> bool {
        true
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    /// `mul` returns the product of two words in two words.
    fn multiplies_wide(&self) -> bool {
        true
    }

    /// `adc` and `sbb` carry from one digit to the next in the flags.
    fn runs_digits(&self) -> bool {
        true
    }

    /// A count of ones needs `popcnt`, which is past the baseline, but the
    /// counts of zeros use `bsf` and `bsr`, with a jump for zero.
    fn counts(&self) -> barb::Counts {
        let zeros = barb::Counts::NONE
            .with(barb::Count::TrailingZeros)
            .with(barb::Count::LeadingZeros);
        if EXTENSIONS.popcnt {
            zeros.with(barb::Count::Ones)
        } else {
            zeros
        }
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        startup_parameters(program, "x86-64-linux")
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        self.emit_with(program, Favour::Speed, SymbolTable::Omitted)
    }

    fn emit_with(&self, program: &Program, favour: Favour, symbols: SymbolTable) -> Vec<u8> {
        // A program written with its symbols is one to profile, so each
        // function keeps a frame pointer for a profiler to walk the stack.
        let frame_pointers = if symbols == SymbolTable::Written {
            selected::FramePointers::Kept
        } else {
            selected::FramePointers::Omitted
        };
        let imports = imports(program);
        let program = imports.program.as_ref().unwrap_or(program);
        let allocated = selected::select_and_allocate_with(
            program,
            favour,
            frame_pointers,
            imports.vdso,
            imports.nogfx,
        )
        .expect("accepted machine IR has a valid x86 selected allocation");
        let code = encode::encode(&allocated);
        elf::image(&code, program, symbols, imports.nogfx)
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, true)
    }
}

struct Imports {
    program: Option<Program>,
    /// Written by the Faun entry from the kernel's aux vector.
    vdso: Option<DataId>,
    /// Written by the ELF interpreter before Faun's entry runs.
    nogfx: Option<DataId>,
}

fn imports(program: &Program) -> Imports {
    let mut clock = false;
    let mut nogfx = false;
    for function in program.functions() {
        if let Some(symbol) = function.external() {
            match program.name(symbol) {
                "clock_now!" => clock = true,
                "nogfx_submit_probe!" => nogfx = true,
                _ => {}
            }
        }
    }
    let mut extended = (clock || nogfx).then(|| program.clone());
    let vdso = clock.then(|| extended.as_mut().expect("clock import").global(&[0; 8]));
    let nogfx = nogfx.then(|| {
        let program = extended.as_mut().expect("NoGFX import");
        let used = program.globals().len();
        if !used.is_multiple_of(8) {
            program.global(&[0; 8][..8 - used % 8]);
        }
        program.global(&[0; 8])
    });
    Imports {
        program: extended,
        vdso,
        nogfx,
    }
}

struct Code {
    bytes: Vec<u8>,
    relocs: Vec<Reloc>,
    functions: Vec<(FunctionId, usize)>,
}

struct Reloc {
    offset: usize,
    data: DataId,
}
