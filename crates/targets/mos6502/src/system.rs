//! The routines each machine performs itself, each expanded where a program
//! calls it. A machine's table is the only list of them: acceptance asks it
//! for a routine by name, planning reads from it what each needs before any
//! body is lowered, and lowering finds each call's body in it.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::lower::Site;
use crate::nes::SHOW_FRAME;
use crate::{ARGC, HOOK_READ, HOOK_WRITE};
use faun_machine::platform::WIDE_PRODUCT;
use faun_machine::targets::find_routine;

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
    // sim65 handles a `jsr` to one of its hooks itself.
    ("write!", performs(|site| site.stream(HOOK_WRITE))),
    ("read!", performs(|site| site.stream(HOOK_READ))),
    ("open!", performs(|site| site.open())),
    ("close!", performs(|site| site.close())),
    EXIT,
    HEAP_START,
    HEAP_BYTES,
    ("argument_count!", reads_arguments(argument_count)),
    ("argument_byte!", reads_arguments(argument_byte)),
    PRODUCT,
];

pub(crate) const NES: &Table = &[
    EXIT,
    HEAP_START,
    HEAP_BYTES,
    // The console exposes all its hardware through memory.
    ("poke!", performs(poke)),
    ("peek!", performs(peek)),
    // Waits for the cartridge's routine to show the next frame.
    ("frame_shown!", performs(|site| site.call(SHOW_FRAME))),
    PRODUCT,
];

/// Ends the program with its status, by a jump to where the machine takes
/// it: sim65's exit hook, or the cartridge's halt. Both take only its low
/// byte.
const EXIT: (&str, Routine) = ("exit!", reads_a_byte(|site| site.exit()));

/// The heap is the memory between the image or the globals and the frames,
/// which lowering splits.
const HEAP_START: (&str, Routine) = ("heap_start", places_heap(|site| site.heap_start()));
const HEAP_BYTES: (&str, Routine) = ("heap_bytes", places_heap(|site| site.heap_bytes()));

const PRODUCT: (&str, Routine) = (WIDE_PRODUCT, performs(|site| site.wide_product()));

/// The program asks the hook for its arguments as it starts, and keeps how
/// many there are and where their addresses are.
fn argument_count(site: &mut Site) {
    site.pair(ARGC);
}

fn argument_byte(site: &mut Site) {
    site.argument_byte();
}

/// Reads the byte exactly once.
fn peek(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.load_absolute(at),
        None => site.load_through(),
    }
}

/// A store through a pointer reads the byte first, and several console
/// registers count reads, so only memory may be written through one.
fn poke(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.store_absolute(at),
        None => site.store_through(),
    }
}

/// The routines in `table` that `program` calls.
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
