# Working on Faun

Use [rustup](https://rustup.rs/) and a C compiler, or enter `nix develop`.
Run commands from the repository root. Cargo builds the CLI by default.

```sh
cargo build --locked
cargo run -- check examples/hello.fn
cargo run -- run examples/hello.fn
```

## Test the part you changed

| Change                             | Command                                                 |
| ---------------------------------- | ------------------------------------------------------- |
| Lexer or parser                    | `cargo test -p faun-syntax`                             |
| Name resolution, types or lowering | `cargo test -p faun-frontend`                           |
| Barb                               | `cargo test -p faun-barb`                               |
| One CLI test                       | `cargo test -p faun --test usage bare_faun_prints_help` |
| Standard library                   | `just test-std`                                         |
| Editor grammar                     | `just editor::test`                                     |

Edit [std](std/README.md) and run `just test-std` repeatedly. The recipe
builds a missing debug compiler and reads Faun files from disk. After a
Rust change, run `cargo build` to update that compiler.

## Before opening a pull request

Read the [style guide](docs/development/STYLE.md). Keep examples runnable.
The documentation tests run each Markdown block fenced with `ruby` as a
Faun program. Mark fragments with `ruby ignore`.

```sh
nix develop --command just fmt
nix develop --command just check
nix develop .#test --command just test
```

The default shell provides Rust, Just, Python and formatters. The test shell
adds nextest, Wasmtime, sim65, Unicorn and the editor grammar tools. Use it
for [fuzzing](crates/fuzz/README.md) and `just bless` too. Review the diff
after blessing diagnostics or the float recognition table.

The full test job runs Python tests, workspace tests, doctests and the
[Tree-sitter corpus](editors/tree-sitter-faun/README.md). CI runs NES and
native Windows tests separately. See the [workflow](.github/workflows/check.yml)
for the exact commands.

## Find a compiler stage

- [Syntax](crates/syntax) reads one file. Tools can call `parse` without a
  package, host or standard library.
- [Frontend](crates/frontend) loads a package and resolves names with
  `resolve_package`. Then `check_resolved` infers types and checks patterns.
  `lower_checked` specializes definitions and emits unoptimized Barb for
  applications.
- [Barb](crates/barb), [core](crates/core) and [targets](crates/targets)
  optimize and generate machine code. See the [architecture](docs/compiler/architecture.md).

## Measure a change

```sh
cargo bench -p faun-syntax --bench parse
cargo bench -p faun-frontend --bench check
cargo bench -p faun-frontend --bench barb
```

The check benchmark includes checking the standard library from source.
The Barb benchmark uses the built-in snapshot and stops before optimization.
Add `-- hello` to the Barb command to measure one example.

To time the generated programs on Linux, run `just bench 3` with an
available CPU number. To compare compiler revisions across targets, see
[the evaluator](eval/RATCHET.md). List specialist recipes with
`just --list eval` and `just --list editor`.

## Release binaries

Publishing a GitHub release triggers the [release workflow](.github/workflows/release.yml).
It builds a standalone compiler on x86-64 Linux, x86-64 Windows and Apple
Silicon macOS. Each runner tries both README examples before uploading its
archive with the executable and license. A branch push never publishes a
release.
