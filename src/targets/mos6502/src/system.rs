//! The system routines of each machine, such as `write!` and `poke!`.
//!
//! A program declares these routines without a body. The compiler writes the
//! code of a routine at each place that calls it. Each machine has one table of
//! its routines, and a program that calls any other routine is rejected.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::lower::Site;
use crate::nes::SHOW_FRAME;
use crate::{ARGC, HOOK_READ, HOOK_WRITE};
use faun_machine::targets::find_routine;

/// Writes the code of a routine at one of its calls.
pub(crate) type Body = fn(&mut Site<'_, '_>);

/// A routine and what must be known about it before any function is lowered.
#[derive(Clone, Copy)]
pub(crate) struct Routine {
    pub(crate) body: Body,
    /// The number of low bits that the routine reads from each operand.
    pub(crate) reads: u16,
    /// Whether the routine reads the program's arguments. The program then
    /// fetches them from the simulator when it starts.
    pub(crate) arguments: bool,
    /// Whether the routine returns the heap's address or size. Memory is set
    /// aside for a heap only if the program calls such a routine.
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

const fn reads_a_byte(body: Body) -> Routine {
    Routine {
        reads: 8,
        ..performs(body)
    }
}

const fn reads_arguments(body: Body) -> Routine {
    Routine {
        arguments: true,
        ..performs(body)
    }
}

const fn places_heap(body: Body) -> Routine {
    Routine {
        heap: true,
        ..performs(body)
    }
}

/// Routines and their names. A name is either declared in the machine's Faun
/// package or used by the compiler itself, like `heap_start`.
pub(crate) type Table = [(&'static str, Routine)];

pub(crate) const SIM65: &Table = &[
    // sim65 runs its hooks itself when a program calls their addresses.
    ("write!", performs(|site| site.stream(HOOK_WRITE))),
    ("read!", performs(|site| site.stream(HOOK_READ))),
    ("open!", performs(|site| site.open())),
    ("close!", performs(|site| site.close())),
    EXIT,
    HEAP_START,
    HEAP_BYTES,
    ("argument_count!", reads_arguments(argument_count)),
    ("argument_byte!", reads_arguments(argument_byte)),
];

pub(crate) const NES: &Table = &[
    EXIT,
    HEAP_START,
    HEAP_BYTES,
    // The console's hardware is controlled through memory addresses.
    ("poke!", performs(poke)),
    ("peek!", performs(peek)),
    // Returns after the next frame is shown.
    ("frame_shown!", performs(|site| site.call(SHOW_FRAME))),
];

/// Jumps to the address that ends the program, with the status in `A`. The
/// status is one byte.
const EXIT: (&str, Routine) = ("exit!", reads_a_byte(|site| site.exit()));

/// The heap is between the image and the frames on sim65, and between the
/// globals and the frames on the NES.
const HEAP_START: (&str, Routine) = ("heap_start", places_heap(|site| site.heap_start()));
const HEAP_BYTES: (&str, Routine) = ("heap_bytes", places_heap(|site| site.heap_bytes()));

/// The start of the program stored the number of arguments in `ARGC`.
fn argument_count(site: &mut Site) {
    site.pair(ARGC);
}

fn argument_byte(site: &mut Site) {
    site.argument_byte();
}

/// Reads the byte exactly once, because reading a hardware register can change
/// it.
fn peek(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.load_absolute(at),
        None => site.load_through(),
    }
}

/// `sta (pair),y` reads the byte before it writes it, and some of the console's
/// registers change when they are read. An address known at compile time is
/// therefore written with `sta address`. An address computed at run time should
/// only be one of ordinary memory.
fn poke(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.store_absolute(at),
        None => site.store_through(),
    }
}

pub(crate) fn called<'t>(
    table: &'t Table,
    program: &'t faun_machine::ir::Program,
) -> impl Iterator<Item = Routine> + 't {
    program
        .called_externals()
        .filter_map(|name| find_routine(table, name))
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
