//! The routines the code generator answers itself.

use crate::assembler::Literal;
use crate::select::Operation;
use faun_machine::ir::Width;

/// The operation that performs a routine.
///
/// `peek8!` to `poke32!` each read or write one register once, at its own
/// width. `wait_interrupt!` returns once an interrupt is pending. No handler
/// runs: a target masks interrupts where a program starts, and the program
/// reads what happened from the device that asked.
pub(crate) fn operation(routine: &str) -> Option<Operation> {
    let load = |width| Operation::Load { width, offset: 0 };
    let store = |width| Operation::Store { width, offset: 0 };
    Some(match routine {
        "peek8!" => load(Width::Byte),
        "peek16!" => load(Width::Bits16),
        "peek32!" => load(Width::Word),
        "poke8!" => store(Width::Byte),
        "poke16!" => store(Width::Bits16),
        "poke32!" => store(Width::Word),
        "heap_start" => Operation::Constant(Literal::HeapStart),
        "heap_bytes" => Operation::Constant(Literal::HeapBytes),
        "wait_interrupt!" => Operation::WaitForInterrupt,
        "exit!" => Operation::Exit,
        _ => return None,
    })
}

/// Whether the generator performs `routine`.
#[must_use]
pub fn performs(routine: &str) -> bool {
    operation(routine).is_some()
}
