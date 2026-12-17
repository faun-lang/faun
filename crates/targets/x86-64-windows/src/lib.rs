//! The x86-64 Windows backend. The code generator is `faun_x86_64`, and this
//! crate is what is Windows's own: how a program starts, the functions of
//! Windows it calls and the PE image.

mod import;
mod pe;
mod system;
#[cfg(test)]
mod tests;

use faun_machine::ir::Program;
use faun_machine::targets::{ImageFile, Instructions, SymbolTable, Target, Tuning};
use faun_x86_64::{FramePointers, Level, Options};
use system::Windows;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct X86_64Windows {
    pub level: Level,
}

/// As `--help` shows the default target: by name, with any level but the
/// default.
impl std::fmt::Debug for X86_64Windows {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("X86_64Windows")?;
        if self.level != Level::DEFAULT {
            write!(f, " at {}", self.level.name())?;
        }
        Ok(())
    }
}

/// The target at the default level, x86-64-v3. A processor older than
/// that runs an image built with `--level x86-64-v1`.
pub const X86_64_WINDOWS: X86_64Windows = X86_64Windows {
    level: Level::DEFAULT,
};

const LEVELS: [&dyn Target; 4] = [
    &X86_64Windows { level: Level::V1 },
    &X86_64Windows { level: Level::V2 },
    &X86_64Windows { level: Level::V3 },
    &X86_64Windows { level: Level::V4 },
];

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
        system::find(routine).is_some()
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    fn instructions(&self) -> Instructions {
        faun_x86_64::instructions(self.level)
    }

    fn level(&self) -> Option<&'static str> {
        Some(self.level.name())
    }

    fn levels(&self) -> &'static [&'static dyn Target] {
        &LEVELS
    }

    fn tuning(&self) -> Tuning {
        faun_x86_64::tuning(self.level)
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
        let options = Options {
            level: self.level,
            frame_pointers: FramePointers::Omitted,
        };
        let selection = faun_x86_64::select(program, options, system::ROUTINES)
            .expect("accepted machine IR has an x86 selection");
        let mut program = program.clone();
        let padding = program.globals().len().next_multiple_of(8) - program.globals().len();
        program.global(&vec![0; padding]);
        let slots = program.global(&[0; Windows::SLOTS_BYTES]);
        let mut windows = Windows::for_selection(slots, &selection, &mut program);
        let code = faun_x86_64::generate(&mut program, &selection, options, &mut windows)
            .expect("accepted machine IR has a valid x86 selected allocation");
        pe::image(&code, &program, slots, windows.called())
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Executable(".exe")
    }
}
