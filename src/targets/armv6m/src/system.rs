//! The board's own routines, such as `peek32!`. Each is expanded where the
//! program calls it.
//!
//! [`ROUTINES`] is the only list of them. The compiler checks a program's
//! routines against it, and code generation takes each routine's body from it.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::assembler::Literal;
use crate::select::Body;
use faun_machine::ir::Width;

pub(crate) const ROUTINES: &[(&str, Body)] = &[
    // Each of these accesses a device register once, at exactly this width.
    ("peek8!", |site| site.load(Width::Byte)),
    ("peek16!", |site| site.load(Width::Bits16)),
    ("peek32!", |site| site.load(Width::Word)),
    ("poke8!", |site| site.store(Width::Byte)),
    ("poke16!", |site| site.store(Width::Bits16)),
    ("poke32!", |site| site.store(Width::Word)),
    // The heap is above the globals, at an address that the image chooses.
    ("heap_start", |site| site.literal(Literal::HeapStart)),
    ("heap_bytes", |site| site.literal(Literal::HeapBytes)),
    // Returns once an interrupt is pending. Interrupts are masked when the
    // program starts, so no handler runs. The program reads the device to find
    // out what happened.
    ("wait_interrupt!", |site| site.wait_for_interrupt()),
    // The image's stop code expects the status in the register that this uses.
    ("exit!", |site| site.exit()),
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
