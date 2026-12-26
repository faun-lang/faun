//! The board's own routines, such as `peek32!`. Each is expanded where the
//! program calls it.
//!
//! [`ROUTINES`] is the only list of them. The compiler checks a program's
//! routines against it, and code generation takes each routine's operation from it.

use crate::assembler::Literal;
use crate::select::Operation;
use faun_machine::ir::Width;

const fn load(width: Width) -> Operation {
    Operation::Load { width, offset: 0 }
}

const fn store(width: Width) -> Operation {
    Operation::Store { width, offset: 0 }
}

pub(crate) const ROUTINES: &[(&str, Operation)] = &[
    // Each of these accesses a device register once, at exactly this width.
    ("peek8!", load(Width::Byte)),
    ("peek16!", load(Width::Bits16)),
    ("peek32!", load(Width::Word)),
    ("poke8!", store(Width::Byte)),
    ("poke16!", store(Width::Bits16)),
    ("poke32!", store(Width::Word)),
    // The heap is above the globals, at an address that the image chooses.
    ("heap_start", Operation::Constant(Literal::HeapStart)),
    ("heap_bytes", Operation::Constant(Literal::HeapBytes)),
    // Returns once an interrupt is pending. Interrupts are masked when the
    // program starts, so no handler runs. The program reads the device to find
    // out what happened.
    ("wait_interrupt!", Operation::WaitForInterrupt),
    // The image's stop code expects the status in the register that this uses.
    ("exit!", Operation::Exit),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Armv6mMkr1010, names);
    }
}
