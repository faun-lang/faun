//! The routines each machine performs itself, each expanded where a program
//! calls it. A machine's table is the only list of them: acceptance asks it
//! for a routine by name, and lowering finds each call's body in it.

mod console;
mod control;
mod heap;
mod sim65;
#[cfg(test)]
mod tests;

use crate::lower::Site;

/// What performs a system routine where a program calls it.
pub(crate) type Body = fn(&mut Site<'_, '_>);

/// Each routine's name, in the machine's Faun package or as the compiler
/// calls it, and the body that performs it.
pub(crate) type Table = [(&'static str, Body)];

pub(crate) const SIM65: &Table = &[
    ("write!", sim65::write),
    ("read!", sim65::read),
    ("open!", sim65::open),
    ("close!", sim65::close),
    ("exit!", control::exit),
    ("heap_start", heap::heap_start),
    ("heap_bytes", heap::heap_bytes),
    ("argument_count!", sim65::argument_count),
    ("argument_array", sim65::argument_array),
];

pub(crate) const NES: &Table = &[
    ("exit!", control::exit),
    ("heap_start", heap::heap_start),
    ("heap_bytes", heap::heap_bytes),
    ("poke!", console::poke),
    ("peek!", console::peek),
    ("frame_shown!", console::frame_shown),
];

/// The body of the routine called `name` in `table`.
pub(crate) fn find(table: &Table, name: &str) -> Option<Body> {
    table
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, body)| body)
}
