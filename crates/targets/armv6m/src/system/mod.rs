//! The routines the board performs itself, each expanded where a program
//! calls it. This table is the only list of them: acceptance asks it for a
//! routine by name, and code generation finds each call's body in it.

mod control;
mod heap;
mod registers;

use crate::Body;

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Armv6mMkr1010, names);
    }
}
