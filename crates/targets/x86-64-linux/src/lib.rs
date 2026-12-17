//! The x86-64 Linux backend. The code generator is `faun_x86_64`, and this
//! crate is what is Linux's own: how a program starts, its system calls and
//! the ELF image.

mod elf;
mod system;
#[cfg(test)]
mod tests;
mod vdso;

use faun_machine::ir::Program;
use faun_machine::ir::natural::Heap;
use faun_machine::targets::{ImageFile, Instructions, SymbolTable, Target, Tuning};
use faun_x86_64::{Effect, FramePointers, Level, Options};
use system::{Linux, SignalStack};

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
            blocks: faun_machine::ir::block::Native::Moves(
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
        let mut program = program.clone();
        let mut linux = linux_for(&mut program);
        let options = Options {
            frame_pointers,
            level: self.level,
        };
        let base = elf::text_offset(&program);
        let code =
            faun_x86_64::generate_at(&mut program, options, &mut linux, system::ROUTINES, base)
                .expect("accepted machine IR has a valid x86 selected allocation");
        elf::image(&code, &program, symbols)
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Executable("")
    }
}

/// The start of a program that reads a clock writes the address of the vDSO's
/// `clock_gettime` to a word of it, or zero where the kernel mapped none.
fn linux_for(program: &mut Program) -> Linux {
    let vdso = calls(program, Effect::Clock).then(|| program.global(&[0; 8]));
    let signal_stack = SignalStack::in_program(program);
    Linux {
        vdso,
        reads_arguments: calls(program, Effect::Arguments),
        signal_stack,
        fma: faun_x86_64::fma_slot(program),
    }
}

/// Whether `program` calls a routine with `effect`.
fn calls(program: &Program, effect: Effect) -> bool {
    program
        .functions()
        .iter()
        .filter_map(faun_machine::ir::Function::external)
        .filter_map(|symbol| system::find(program.name(symbol)))
        .any(|routine| routine.plan.effect == effect)
}
