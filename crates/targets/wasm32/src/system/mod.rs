//! The routines the target performs itself, each expanded where a program
//! calls it. This table is the only list of them: acceptance asks it for a
//! routine by name, planning reads from it what each needs before any body
//! is lowered, and lowering finds each call's body in it.

mod arguments;
mod clocks;
mod control;
mod floats;
mod memory;
mod streams;

use crate::lower::Site;

/// What performs a system routine where a program calls it.
pub(crate) type Body = fn(&mut Site<'_, '_>);

/// A routine's body, and what the module must hold for it, which is settled
/// before any body is lowered.
#[derive(Clone, Copy)]
pub(crate) struct Routine {
    pub(crate) body: Body,
    /// The WASI functions the body calls, which the module imports.
    pub(crate) imports: &'static [&'static str],
    /// Whether each call writes through a vector of its own, which memory
    /// keeps for it.
    pub(crate) iovec: bool,
    /// Whether the body ends the program with its operand as the status, by
    /// `proc_exit`, or by a return from `_start` where that is a known zero.
    pub(crate) ends: bool,
}

const fn performs(body: Body, imports: &'static [&'static str]) -> Routine {
    Routine {
        body,
        imports,
        iovec: false,
        ends: false,
    }
}

/// A routine that moves bytes through a vector of its own.
const fn transfers(body: Body, imports: &'static [&'static str]) -> Routine {
    Routine {
        iovec: true,
        ..performs(body, imports)
    }
}

/// A routine that ends the program, which imports `proc_exit` unless every
/// call is a return from `_start`.
const fn ends(body: Body) -> Routine {
    Routine {
        ends: true,
        ..performs(body, &[])
    }
}

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what performs it.
pub(crate) const ROUTINES: &[(&str, Routine)] = &[
    ("write!", transfers(streams::write, &["fd_write"])),
    ("read!", transfers(streams::read, &["fd_read"])),
    (
        "write_pieces!",
        performs(streams::write_pieces, &["fd_write"]),
    ),
    ("size!", performs(streams::size, &["fd_filestat_get"])),
    ("open!", performs(streams::open, &["path_open"])),
    ("close!", performs(streams::close, &["fd_close"])),
    ("random!", performs(clocks::random, &["random_get"])),
    ("clock!", performs(clocks::clock, &["clock_time_get"])),
    ("sleep!", performs(clocks::sleep, &["poll_oneoff"])),
    ("exit!", ends(control::exit)),
    ("grow", performs(memory::grow, &[])),
    (
        "argument_count!",
        performs(arguments::count, &["args_sizes_get"]),
    ),
    // Asking for the arguments needs their size as well.
    (
        "argument_byte!",
        performs(arguments::byte, &["args_sizes_get", "args_get"]),
    ),
    // The compiler asks for a binary64 computation by a routine, as the
    // pattern is wider than a word, and wasm computes it by an instruction.
    (floats::ADD.name(), performs(floats::add, &[])),
    (floats::SUB.name(), performs(floats::sub, &[])),
    (floats::MUL.name(), performs(floats::mul, &[])),
    (floats::DIV.name(), performs(floats::div, &[])),
    (floats::SQRT.name(), performs(floats::sqrt, &[])),
    (floats::NOT_ABOVE.name(), performs(floats::not_above, &[])),
];

/// The routine called `name`.
pub(crate) fn find(name: &str) -> Option<Routine> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, routine)| routine)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Wasm32Wasi, names);
    }

    /// Every binary64 computation the compiler may ask for is in the table, as
    /// a wasm word is narrower than its pattern.
    #[test]
    fn performs_every_wide_float() {
        use faun_machine::targets::Target as _;
        for float in faun_machine::platform::WideFloat::ALL {
            assert!(crate::Wasm32Wasi.provides(float.name()), "{}", float.name());
        }
    }
}
