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

use faun_machine::ir::Program;
use faun_machine::ir::natural::Heap;
use faun_machine::targets::{SymbolTable, Target, write_image};
use faun_x86_64::{FramePointers, Options};
use system::{Linux, SignalStack};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86_64Linux;

impl Target for X86_64Linux {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        faun_x86_64::CALL_ABI
    }

    fn name(&self) -> &'static str {
        "x86_64-linux"
    }

    fn word(&self) -> u16 {
        faun_x86_64::WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        faun_x86_64::performs(routine) || system::number(routine).is_some()
    }

    /// A large block is a mapping of its own, grown by `mremap`.
    fn heap(&self) -> Heap {
        Heap::Mapped {
            first_bytes: 64 * 1024,
        }
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    /// SSE2 is part of x86-64, so every processor has scalar binary32 and
    /// binary64 arithmetic, and a process starts with rounding to
    /// nearest-even and exceptions masked.
    /// `cmov` chooses between two values.
    fn chooses(&self) -> bool {
        true
    }

    /// The sieve's count of its flags mispredicted 83 thousand branches in a
    /// million; as a choice, 800, at 0.3% fewer instructions.
    fn chooses_over_branches(&self) -> bool {
        true
    }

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

    /// Copies and fills by moves, a loop or a string instruction.
    fn blocks(&self) -> faun_machine::ir::block::Native {
        faun_machine::ir::block::Native::Moves(faun_machine::ir::block::Placement::Shared)
    }

    fn counts(&self) -> barb::Counts {
        faun_x86_64::counts()
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        self.emit_with(program, SymbolTable::Omitted)
    }

    fn emit_with(&self, program: &Program, symbols: SymbolTable) -> Vec<u8> {
        // A program written with its symbols is one to profile, so each
        // function keeps a frame pointer for a profiler to walk the stack.
        let frame_pointers = if symbols == SymbolTable::Written {
            FramePointers::Kept
        } else {
            FramePointers::Omitted
        };
        let mut program = program.clone();
        let mut linux = linux_for(&mut program);
        let program = &program;
        let options = Options { frame_pointers };
        let code = faun_x86_64::generate(program, options, &mut linux)
            .expect("accepted machine IR has a valid x86 selected allocation");
        elf::image(&code, program, symbols)
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, true)
    }
}

/// The start of a program that reads a clock writes the address of the vDSO's
/// `clock_gettime` to a word of it, or zero where the kernel mapped none.
fn linux_for(program: &mut Program) -> Linux {
    let vdso = calls(program, &["clock!"]).then(|| program.global(&[0; 8]));
    let signal_stack = SignalStack::in_program(program);
    Linux {
        vdso,
        reads_arguments: calls(program, &["argument_count", "argument_array"]),
        signal_stack,
    }
}

fn calls(program: &Program, routines: &[&str]) -> bool {
    program
        .functions()
        .iter()
        .filter_map(faun_machine::ir::Function::external)
        .any(|symbol| routines.contains(&program.name(symbol)))
}
