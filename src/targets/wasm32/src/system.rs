//! The routines the target performs itself, each expanded where a program
//! calls it. This table is the only list of them: acceptance asks it for a
//! routine by name, planning reads from it what each needs before any body
//! is lowered, and lowering finds each call's body in it.

#![allow(
    clippy::redundant_closure_for_method_calls,
    reason = "a method of `Site` does not take every lifetime, as a `Body` must"
)]

use crate::lower::{Site, Strings};
use barb::float::Operation;
use faun_machine::platform::WideFloat;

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
    // A descriptor's bytes move where they lie, through WASI's vectors of
    // address and length.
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
    // One `fd_write`, as the pieces are already its vectors.
    (
        "write_pieces!",
        performs(|site| site.write_pieces(), &["fd_write"]),
    ),
    ("size!", performs(|site| site.size(), &["fd_filestat_get"])),
    // Opens a name below the first directory the runner passes.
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
    // Waits until a clock reaches a deadline.
    ("sleep!", performs(|site| site.sleep(), &["poll_oneoff"])),
    ("exit!", ends(|site| site.exit())),
    // Memory grows by wasm's pages, which the program asks for as it needs
    // them.
    ("grow", performs(|site| site.grow(), &[])),
    // WASI says how many arguments there are at each count, and a program
    // that reads them has them written to its memory as it starts. Asking for
    // them needs their size as well.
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
    // The compiler asks for a binary64 computation by a routine, as the
    // pattern is wider than a word. Each is one of wasm's `f64` instructions,
    // on patterns held as `f64` where only these routines read them.
    (ADD.name(), performs(|site| site.float(ADD), &[])),
    (SUB.name(), performs(|site| site.float(SUB), &[])),
    (MUL.name(), performs(|site| site.float(MUL), &[])),
    (DIV.name(), performs(|site| site.float(DIV), &[])),
    (SQRT.name(), performs(|site| site.float(SQRT), &[])),
    // True when unordered or the first is at most the second.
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

    /// Every binary64 computation the compiler may ask for is in the table, as
    /// a wasm word is narrower than its pattern.
    #[test]
    fn performs_every_wide_float() {
        use faun_machine::targets::Target as _;
        for float in WideFloat::ALL {
            assert!(crate::Wasm32Wasi.provides(float.name()), "{}", float.name());
        }
    }
}
