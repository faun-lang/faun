//! The routines the board performs itself, each expanded where a program
//! calls it. This table is the only list of them: acceptance asks it for a
//! routine by name, and code generation finds each call's body in it.

mod control;
mod heap;
mod registers;
#[cfg(test)]
mod tests;

use faun_thumb::Body;

pub(crate) const ROUTINES: &[(&str, Body)] = &[
    ("peek8!", registers::peek8),
    ("peek16!", registers::peek16),
    ("peek32!", registers::peek32),
    ("poke8!", registers::poke8),
    ("poke16!", registers::poke16),
    ("poke32!", registers::poke32),
    ("heap_start", heap::heap_start),
    ("heap_bytes", heap::heap_bytes),
    ("wait_interrupt!", control::wait_interrupt),
    ("exit!", control::exit),
];
