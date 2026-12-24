//! What is Linux's own: how a program starts, its system calls and the ELF
//! image.

pub(crate) mod child;
mod dwarf;
mod elf;
mod start;
mod system;
#[cfg(test)]
mod tests;
mod threads;
mod vdso;

use crate::features::Level;
use crate::selected::FramePointers;
use crate::{Options, generate, select};
use faun_machine::ir::Program;
use faun_machine::targets::SymbolTable;
use system::Linux;
pub(crate) use system::ROUTINES;
pub(crate) use threads::{clone_thread, end_thread, restart_thread};

pub(crate) fn emit(program: &Program, level: Level, symbols: SymbolTable) -> Vec<u8> {
    // A program written with its symbols is one to profile, so each
    // function keeps a frame pointer for a profiler to walk the stack.
    let frame_pointers = if symbols == SymbolTable::Written {
        FramePointers::Kept
    } else {
        FramePointers::Omitted
    };
    let options = Options {
        level,
        frame_pointers,
    };
    let selection =
        select(program, options, ROUTINES).expect("accepted machine IR has an x86 selection");
    let mut program = program.clone();
    let mut linux = Linux::for_selection(&selection, &mut program);
    let base = elf::text_offset(&program);
    let code = generate(&mut program, &selection, options, &mut linux, base)
        .expect("accepted machine IR has a valid x86 selected allocation");
    elf::image(&code, &program, symbols)
}

/// The instructions of `program`, as [`emit`] writes them.
#[cfg(test)]
fn allocate(program: &Program, options: Options) -> Result<crate::machine::Allocated, String> {
    let selection = select(program, options, ROUTINES)?;
    let mut program = program.clone();
    let mut linux = Linux::for_selection(&selection, &mut program);
    crate::selected::allocate(&selection, &program, options, &mut linux)
}
