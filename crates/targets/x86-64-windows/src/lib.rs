//! The x86-64 Windows backend. The code generator is `faun_x86_64`, and this
//! crate is what is Windows's own: how a program starts, the functions of
//! Windows it calls and the PE image.

mod import;
mod pe;
mod system;
#[cfg(test)]
mod tests;

use std::io;
use std::path::{Path, PathBuf};

use faun_machine::ir::Program;
use faun_machine::targets::{SymbolTable, Target, write_image};
use faun_x86_64::{FramePointers, Options};
use import::Import;
use system::Windows;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86_64Windows;

impl Target for X86_64Windows {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        faun_x86_64::CALL_ABI
    }

    fn name(&self) -> &'static str {
        "x86_64-windows"
    }

    fn word(&self) -> u16 {
        faun_x86_64::WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        // The generator's `events!` is Linux's.
        routine != "events!"
            && (faun_x86_64::performs(routine) || system::number(routine).is_some())
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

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

    fn multiplies_wide(&self) -> bool {
        true
    }

    fn runs_digits(&self) -> bool {
        true
    }

    fn counts(&self) -> barb::Counts {
        faun_x86_64::counts()
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        if let Some(name) = program.parameter_names(program.entry()).next() {
            return Err(format!(
                "{} cannot supply entry parameter 0 `{name}`",
                self.name()
            ));
        }
        Ok(())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        self.emit_with(program, SymbolTable::Omitted)
    }

    /// An image has no table of symbols for a profiler to read.
    fn emit_with(&self, program: &Program, _: SymbolTable) -> Vec<u8> {
        let mut program = program.clone();
        let padding = program.globals().len().next_multiple_of(8) - program.globals().len();
        program.global(&vec![0; padding]);
        let slots = program.global(&[0; Import::SLOTS_BYTES + 8]);
        let mut system = Windows::new(slots);
        let options = Options {
            frame_pointers: FramePointers::Omitted,
        };
        let code = faun_x86_64::generate(&program, options, &mut system)
            .expect("accepted machine IR has a valid x86 selected allocation");
        pe::image(&code, &program, slots, system.imports())
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        let suffix = if output
            .extension()
            .is_some_and(|extension| extension == "exe")
        {
            ""
        } else {
            ".exe"
        };
        write_image(output, suffix, image, true)
    }
}
