//! The routines the board performs itself, each expanded where a program
//! calls it. This table is the only list of them: acceptance asks it for a
//! routine by name, and code generation finds each call's body in it.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::assembler::Literal;
use crate::select::Body;
use faun_machine::ir::Width;

pub(crate) const ROUTINES: &[(&str, Body)] = &[
    // Each reads or writes one register once, at its own width.
    ("peek8!", |site| site.load(Width::Byte)),
    ("peek16!", |site| site.load(Width::Bits16)),
    ("peek32!", |site| site.load(Width::Word)),
    ("poke8!", |site| site.store(Width::Byte)),
    ("poke16!", |site| site.store(Width::Bits16)),
    ("poke32!", |site| site.store(Width::Word)),
    // The heap is the memory above the globals, which the image places.
    ("heap_start", |site| site.literal(Literal::HeapStart)),
    ("heap_bytes", |site| site.literal(Literal::HeapBytes)),
    // Returns once an interrupt is pending. No handler runs: the start masks
    // interrupts, and the program reads what happened from the device that
    // asked.
    ("wait_interrupt!", |site| site.wait_for_interrupt()),
    // Leaves the status where the image's stop code takes it.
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
