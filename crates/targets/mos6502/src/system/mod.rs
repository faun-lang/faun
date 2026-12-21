//! The routines each machine performs itself, each expanded where a program
//! calls it. A machine's table is the only list of them: acceptance asks it
//! for a routine by name, planning reads from it what each needs before any
//! body is lowered, and lowering finds each call's body in it.

mod console;
mod control;
mod heap;
mod sim65;

use crate::lower::Site;

/// What performs a system routine where a program calls it.
pub(crate) type Body = fn(&mut Site<'_, '_>);

/// A routine's body, and what the program must settle for it before any body
/// is lowered.
#[derive(Clone, Copy)]
pub(crate) struct Routine {
    pub(crate) body: Body,
    /// How many low bits of each operand the body reads.
    pub(crate) reads: u16,
    /// Whether the body reads the arguments, which the start asks the hook
    /// for.
    pub(crate) arguments: bool,
    /// Whether the body answers where the heap is, so that memory keeps one.
    pub(crate) heap: bool,
}

const fn performs(body: Body) -> Routine {
    Routine {
        body,
        reads: u16::MAX,
        arguments: false,
        heap: false,
    }
}

/// A routine that reads only the low byte of each operand, from `A`.
const fn reads_a_byte(body: Body) -> Routine {
    Routine {
        reads: 8,
        ..performs(body)
    }
}

/// A routine that answers from the arguments the start keeps.
const fn reads_arguments(body: Body) -> Routine {
    Routine {
        arguments: true,
        ..performs(body)
    }
}

/// A routine that answers with where the heap is or how large.
const fn places_heap(body: Body) -> Routine {
    Routine {
        heap: true,
        ..performs(body)
    }
}

/// Each routine's name, in the machine's Faun package or as the compiler
/// calls it, and what performs it.
pub(crate) type Table = [(&'static str, Routine)];

pub(crate) const SIM65: &Table = &[
    ("write!", performs(sim65::write)),
    ("read!", performs(sim65::read)),
    ("open!", performs(sim65::open)),
    ("close!", performs(sim65::close)),
    // The exit hook takes only the status's low byte.
    ("exit!", reads_a_byte(control::exit)),
    ("heap_start", places_heap(heap::heap_start)),
    ("heap_bytes", places_heap(heap::heap_bytes)),
    ("argument_count!", reads_arguments(sim65::argument_count)),
    ("argument_byte!", reads_arguments(sim65::argument_byte)),
];

pub(crate) const NES: &Table = &[
    // The cartridge's halt keeps only the status's low byte.
    ("exit!", reads_a_byte(control::exit)),
    ("heap_start", places_heap(heap::heap_start)),
    ("heap_bytes", places_heap(heap::heap_bytes)),
    ("poke!", performs(console::poke)),
    ("peek!", performs(console::peek)),
    ("frame_shown!", performs(console::frame_shown)),
];

/// The routine called `name` in `table`.
pub(crate) fn find(table: &Table, name: &str) -> Option<Routine> {
    table
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, routine)| routine)
}

/// The routines in `table` that `program` calls.
pub(crate) fn called<'t>(
    table: &'t Table,
    program: &'t faun_machine::ir::Program,
) -> impl Iterator<Item = Routine> + 't {
    program
        .called_externals()
        .filter_map(|name| find(table, name))
}

#[cfg(test)]
mod tests {
    use faun_driver::test_support::check_routines;

    use super::*;

    #[test]
    fn routines_match_declarations() {
        check_routines(&crate::Mos6502Sim65, SIM65.iter().map(|&(name, _)| name));
        check_routines(&crate::Mos6502Nes, NES.iter().map(|&(name, _)| name));
    }
}
