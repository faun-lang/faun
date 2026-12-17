# The standard library

The package every Faun program is checked against. `std.fn` is its public
API, `prelude.fn` chooses what every module sees without an import, and
`targets/` holds each target's host.

The source is the reference. Each public method has `expect` lines beneath
it, which are its examples and its tests:

```sh
cargo build --locked
just test-std
```

Run `cargo build` again after changing the compiler. For edits to `.fn` files
in `std/`, repeat only `just test-std`.

The library is built into the compiler. `FAUN_STD` names a directory to
read it from instead, which is how `just test-std` checks the copy being
edited.

The float routines `add`, `sub`, `mul`, `div` and `sqrt` under `float/`
are recognized by a fingerprint of their code. After editing one, run
`just bless` to write the table again.

The [notes](../docs/README.md) say why the library is shaped as it
is, and the [style guide](../docs/development/STYLE.md#faun) has the conventions for
its names.
