//! `ARMv6-M` Thumb code for a program, for any target whose processor runs
//! it.
//!
//! Enter at [`generate`]. It knows nothing of a board: a target adds its own
//! start and handlers to the [`Assembler`] it returns, then chooses where
//! the code, the data and the globals go.

mod assembler;
mod divide;
mod lower;
mod select;

pub use assembler::{
    Access, Alu, Assembler, Cond, Inst, Laid, Literal, LowRegs, PoolEntry, Reg, Section, Size, Sum,
    THUMB,
};
pub use lower::StackUse;
pub use select::{Body, Site, WORD_BITS};

use faun_machine::ir::Program;
use faun_machine::targets::code::Label;

#[derive(Debug)]
pub struct Generated {
    pub asm: Assembler,
    pub entry: Label,
    /// The target binds this to code that ends the program with the status
    /// in r0.
    pub stop: Label,
    pub stack: StackUse,
}

/// `program` must be one the target accepts, so `system`, the target's
/// table of system routines, performs each routine it calls.
///
/// # Errors
/// Reports code the allocator cannot place, which is a compiler bug.
pub fn generate(program: &Program, system: &[(&'static str, Body)]) -> Result<Generated, String> {
    let mut asm = Assembler::default();
    let routines = lower::Routines {
        stop: asm.label(),
        divide: asm.label(),
    };
    let selected = select::select(program, system);
    let lowered = lower::lower(program, &selected, routines, &mut asm)?;
    asm.bind(routines.divide);
    if lowered.divides {
        divide::divide(&mut asm);
    }
    Ok(Generated {
        asm,
        entry: lowered.entry,
        stop: routines.stop,
        stack: lowered.stack,
    })
}

pub const CALL_ABI: faun_machine::targets::CallAbi = faun_machine::targets::CallAbi::Registers {
    arguments: select::CALL_REGISTERS.len(),
    results: select::CALL_REGISTERS.len(),
};
