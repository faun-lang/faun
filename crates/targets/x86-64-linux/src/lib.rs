//! The x86-64 Linux backend. The code generator is `faun_x86_64`, and this
//! crate is what is Linux's own: how a program starts, its system calls and
//! the ELF image.

mod dwarf;
mod elf;
mod system;
#[cfg(test)]
mod tests;
mod vdso;

use faun_machine::ir::Program;
use faun_machine::ir::natural::Heap;
use faun_machine::targets::{ImageFile, Instructions, SymbolTable, Target, Tuning};
use faun_x86_64::{FramePointers, Level, Options};
use system::Linux;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct X86_64Linux {
    pub level: Level,
}

/// As `--help` shows the default target: by name, with any level but the
/// default.
impl std::fmt::Debug for X86_64Linux {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("X86_64Linux")?;
        if self.level != Level::DEFAULT {
            write!(f, " at {}", self.level.name())?;
        }
        Ok(())
    }
}

/// The target at the default level, x86-64-v3. A processor older than
/// that runs an image built with `--level x86-64-v1`.
pub const X86_64_LINUX: X86_64Linux = X86_64Linux {
    level: Level::DEFAULT,
};

const LEVELS: [&dyn Target; 4] = [
    &X86_64Linux { level: Level::V1 },
    &X86_64Linux { level: Level::V2 },
    &X86_64Linux { level: Level::V3 },
    &X86_64Linux { level: Level::V4 },
];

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
        system::find(routine).is_some()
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

    fn instructions(&self) -> Instructions {
        Instructions {
            blocks: faun_machine::ir::block::Native::MovesAndSearches(
                faun_machine::ir::block::Placement::Shared,
            ),
            ..faun_x86_64::instructions(self.level)
        }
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
        let options = Options {
            frame_pointers,
            level: self.level,
        };
        let selection = faun_x86_64::select(program, options, system::ROUTINES)
            .expect("accepted machine IR has an x86 selection");
        let mut program = program.clone();
        let mut linux = Linux::for_selection(&selection, &mut program);
        let base = elf::text_offset(&program);
        let code = faun_x86_64::generate_at(&mut program, &selection, options, &mut linux, base)
            .expect("accepted machine IR has a valid x86 selected allocation");
        elf::image(&code, &program, symbols)
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Executable("")
    }
}

/// The instructions of `program`, as [`X86_64Linux::emit`] writes them.
#[cfg(test)]
fn allocate(program: &Program, options: Options) -> Result<faun_x86_64::Allocated, String> {
    let selection = faun_x86_64::select(program, options, system::ROUTINES)?;
    let mut program = program.clone();
    let mut linux = Linux::for_selection(&selection, &mut program);
    faun_x86_64::allocate(&program, &selection, options, &mut linux)
}
