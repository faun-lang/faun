//! The system routines of this target, such as `write!` and `clock!`.
//!
//! A program declares these routines without a body. The compiler writes the
//! code of a routine at each place that calls it. A program that calls a
//! routine missing from [`ROUTINES`] is rejected.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::lower::{Site, Strings};
use barb::float::Operation;
use faun_machine::platform::WideFloat;

/// Writes the code of a routine at one of its calls.
pub(crate) type Body = fn(&mut Site<'_, '_>);

/// A routine and what must be known about it before any function is lowered.
#[derive(Clone, Copy)]
pub(crate) struct Routine {
    pub(crate) body: Body,
    /// The WASI functions that the routine calls.
    pub(crate) imports: &'static [&'static str],
    /// Whether the routine passes WASI an address and a length in memory. Each
    /// call of the routine then has its own eight bytes for them.
    pub(crate) iovec: bool,
    /// Whether the routine ends the program with its operand as the status. It
    /// calls `proc_exit`, or returns from `_start` if the status is known to be
    /// zero there.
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

const fn transfers(body: Body, imports: &'static [&'static str]) -> Routine {
    Routine {
        iovec: true,
        ..performs(body, imports)
    }
}

/// `proc_exit` isn't in the list of imports, because a program that only ever
/// exits by returning from `_start` doesn't need it.
const fn ends(body: Body) -> Routine {
    Routine {
        ends: true,
        ..performs(body, &[])
    }
}

/// Routines and their names. A name is either declared in the target's Faun
/// package or used by the compiler itself, like `grow`.
pub(crate) const ROUTINES: &[(&str, Routine)] = &[
    // WASI reads and writes the program's bytes in place, at an address and a
    // length.
    (
        "write!",
        transfers(|site| site.stream("fd_write"), &["fd_write"]),
    ),
    (
        "read!",
        transfers(|site| site.stream("fd_read"), &["fd_read"]),
    ),
    ("read_at!", transfers(|site| site.read_at(), &["fd_pread"])),
    (
        "write_at!",
        transfers(|site| site.write_at(), &["fd_pwrite"]),
    ),
    // The pieces are already stored as the array of addresses and lengths that
    // `fd_write` takes.
    (
        "write_pieces!",
        performs(|site| site.write_pieces(), &["fd_write"]),
    ),
    ("size!", performs(|site| site.size(), &["fd_filestat_get"])),
    // Opens a path below the first directory that the runner passes.
    ("open!", performs(|site| site.open(), &["path_open"])),
    ("rename!", performs(|site| site.rename(), &["path_rename"])),
    (
        "remove!",
        performs(|site| site.remove(), &["path_unlink_file"]),
    ),
    ("close!", performs(|site| site.close(), &["fd_close"])),
    ("sync!", performs(|site| site.sync(), &["fd_sync"])),
    ("random!", performs(|site| site.random(), &["random_get"])),
    ("clock!", performs(|site| site.clock(), &["clock_time_get"])),
    ("sleep!", performs(|site| site.sleep(), &["poll_oneoff"])),
    ("exit!", ends(|site| site.exit())),
    // Grows memory by whole pages of 64 KiB.
    ("grow", performs(|site| site.grow(), &[])),
    // `argument_count!` asks WASI each time. `argument_byte!` reads from a copy
    // of the arguments, and making that copy requires their total size, so it
    // needs both functions.
    (
        "argument_count!",
        performs(
            |site| site.string_count(Strings::Arguments),
            &["args_sizes_get"],
        ),
    ),
    (
        "argument_byte!",
        performs(
            |site| site.string_byte(Strings::Arguments),
            &["args_sizes_get", "args_get"],
        ),
    ),
    // The environment's entries are read as the arguments are.
    (
        "environment_count!",
        performs(
            |site| site.string_count(Strings::Environment),
            &["environ_sizes_get"],
        ),
    ),
    (
        "environment_byte!",
        performs(
            |site| site.string_byte(Strings::Environment),
            &["environ_sizes_get", "environ_get"],
        ),
    ),
    // A binary64 number is wider than a word on this target, so the compiler
    // asks for its arithmetic by name. Each operation is one `f64` instruction,
    // and the comparison is two.
    (ADD.name(), performs(|site| site.float(ADD), &[])),
    (SUB.name(), performs(|site| site.float(SUB), &[])),
    (MUL.name(), performs(|site| site.float(MUL), &[])),
    (DIV.name(), performs(|site| site.float(DIV), &[])),
    (SQRT.name(), performs(|site| site.float(SQRT), &[])),
    // True if the first number is at most the second, or if either is NaN.
    (
        WideFloat::NotAbove.name(),
        performs(|site| site.float(WideFloat::NotAbove), &[]),
    ),
];

const ADD: WideFloat = WideFloat::Operation(Operation::Add);
const SUB: WideFloat = WideFloat::Operation(Operation::Sub);
const MUL: WideFloat = WideFloat::Operation(Operation::Mul);
const DIV: WideFloat = WideFloat::Operation(Operation::Div);
const SQRT: WideFloat = WideFloat::Operation(Operation::Sqrt);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Wasm32Wasi, names);
    }

    /// The compiler can ask for any of these, because a binary64 number is
    /// wider than a word on this target.
    #[test]
    fn performs_every_wide_float() {
        use faun_machine::targets::Target as _;
        for float in WideFloat::ALL {
            assert!(crate::Wasm32Wasi.provides(float.name()), "{}", float.name());
        }
    }
}
