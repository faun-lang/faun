//! The x86-64 Linux backend. The code generator is `faun_x86_64`, and this
//! crate is what is Linux's own: how a program starts, its system calls and
//! the ELF image.

mod elf;
mod system;
#[cfg(test)]
mod tests;
mod vdso;

use std::io;
use std::path::{Path, PathBuf};

use faun_core::ir::{DataId, Program};
use faun_core::targets::{Favour, SymbolTable, Target, startup_parameters, write_image};
use faun_x86_64::{FramePointers, Options};
use system::Linux;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86_64Linux;

impl Target for X86_64Linux {
    fn name(&self) -> &'static str {
        "x86_64-linux"
    }

    fn word(&self) -> u16 {
        faun_x86_64::WORD_BITS
    }

    fn provides(&self) -> &'static [&'static str] {
        faun_core::targets::LINUX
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

    fn counts(&self) -> barb::Counts {
        faun_x86_64::counts()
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
            FramePointers::Kept
        } else {
            FramePointers::Omitted
        };
        let with_slot = vdso_slot(program);
        let (program, vdso) = with_slot.as_ref().map_or((program, None), |extended| {
            (&extended.program, Some(extended.slot))
        });
        let options = Options {
            favour,
            frame_pointers,
        };
        let code = faun_x86_64::generate(program, options, &mut Linux { vdso })
            .expect("accepted machine IR has a valid x86 selected allocation");
        elf::image(&code, program, symbols)
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, true)
    }
}

struct ProgramSlot {
    program: Program,
    slot: DataId,
}

/// The program's start writes the address of the vDSO's `clock_gettime` to
/// the slot, or zero where the kernel mapped no vDSO or it has none.
fn vdso_slot(program: &Program) -> Option<ProgramSlot> {
    let reads_a_clock = program
        .functions()
        .iter()
        .filter_map(faun_core::ir::Function::external)
        .any(|symbol| program.name(symbol) == "clock_now!");
    reads_a_clock.then(|| {
        let mut extended = program.clone();
        let slot = extended.global(&[0; 8]);
        ProgramSlot {
            program: extended,
            slot,
        }
    })
}
