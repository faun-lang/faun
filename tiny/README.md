# The new compiler

This compiler checks generic definitions with supported signatures and
checks concrete calls as it follows them from `main!`. It writes an executable
for macOS on Apple silicon, or for Linux on x86-64 or arm64. It supports
[part of the language](CORE.md#supported-programs).

```sh
cargo build --release --locked -p faun-tiny-cli
target/release/tiny-core run tiny/tests/programs/basics/fib.fn
target/release/tiny-core build tiny/tests/programs/basics/fib.fn
```

The Rust build includes the instructions for each target. Building Faun
programs needs no C compiler, external assembler or linker.

`run` compiles a program and runs it, `build` writes `./fib`, and `check` only
looks for errors. `--release` makes the program faster, but it takes longer
to compile. [release.rs](src/release.rs) runs the passes that do this. The command line uses
[lexopt](https://docs.rs/lexopt), because setting up a larger parser such as
bpaf takes a noticeable part of the time to compile a small program.

It has three kinds of crate.

| Crate                                                      | Contents                                                         |
| ---------------------------------------------------------- | ---------------------------------------------------------------- |
| [faun-tiny](src/lib.rs)                                    | Parsing, checking, SSA, the `Target` trait and the command line  |
| [faun-tiny-x86-64](targets/x86-64/src/lib.rs)              | Machine code and the ELF file                                    |
| [faun-tiny-aarch64](targets/aarch64/src/lib.rs)            | Machine code and the Mach-O and ELF files                         |
| [faun-tiny-cli](cli/src/main.rs)                           | The `tiny-core` command, which lists the targets that come with it |

[CORE.md](CORE.md) explains how the compiler works.

## Adding a target

A target can live in this repository or in another one. It implements the two
traits in [target.rs](src/target.rs). `Target::begin` starts an executable.
`Emitter::function` receives each function as [SSA](src/ssa.rs), and
`Emitter::finish` returns the bytes of the file. `Target::has_host` says whether
the target makes the system calls of x86-64 Linux. Without them it refuses
programs that use files, sockets, clocks, tasks or other programs.

[SSA](src/ssa.rs) calls helpers for operations such as growing a list,
sorting and reading standard input. The two native targets share the
[definitions](targets/runtime). Each target supplies its own instructions
for operations on words, system calls and entry to the program. The emitter
[generates the helpers](targets/primitives.rs) that the program calls.
A program that only exits gets no helpers.

A command for the new target needs a short `main`. It can include the other
targets too, and `--target` then selects one.

```rust
fn main() -> std::process::ExitCode {
    faun_tiny::cli::main(&[&X86_64Linux, &Mine])
}
```

## Tests

```sh
cargo test --release --locked -p 'faun-tiny*'
```

[tests/programs](tests/programs) has programs with their expected output, which
the full compiler wrote. [tests/rejected](tests/rejected) has programs that must
fail to compile, with the message that each one should give. The top of
[programs.rs](cli/tests/programs.rs) describes the comments that set a program's
arguments and input. To add a program, write its `.fn` file and let the full
compiler write the output.
[commands.rs](cli/tests/commands.rs) tests the command line.
[refused.rs](cli/tests/refused.rs) checks that this compiler also refuses the
programs that the full compiler's tests refuse.

```sh
cargo build --release --locked -p faun
COMPILER=target/release/faun FAUN_BLESS=1 cargo test --release -p faun-tiny-cli --test programs
```

[fuzz.py](fuzz.py) compares random programs with the full compiler.

With QEMU, Linux on x86-64 can also run what the arm64 target builds. The
programs for macOS have the same code, apart from system calls. QEMU 8
lacks the system call that opens files, so the tests skip the programs that use it.

```sh
TARGET=aarch64-linux RUNNER=qemu-aarch64 cargo test --release -p faun-tiny-cli --test programs
python3 tiny/fuzz.py target/release/faun target/release/tiny-core --target aarch64-linux --runner qemu-aarch64
```

## Comparing two versions

Build the old version, copy its `tiny-core` somewhere, then build the new one
with the same flags. With a checkout of
[faun-lang/benchmarks](https://github.com/faun-lang/benchmarks) beside this
repository, compare the build time, run time and memory of its programs:

```sh
python3 tiny/bench.py programs target/release/tiny-core ../benchmarks --baseline old/tiny-core
```

`scale` compares the build time of large generated programs:

```sh
python3 tiny/bench.py scale target/release/tiny-core --baseline old/tiny-core
```

Put the results in the pull request.
