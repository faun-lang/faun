# The new compiler

This compiler reads a Faun program, checks what `main!` can reach and writes an
executable for Linux x86-64. It supports [part of the language](CORE.md#supported-programs).

```sh
cargo build --release --locked -p faun-tiny-cli
target/release/tiny-core build tiny/tests/programs/basics/fib.fn -o fib
```

It has three kinds of crate.

| Crate                                                      | Contents                                                         |
| ---------------------------------------------------------- | ---------------------------------------------------------------- |
| [faun-tiny](src/lib.rs)                                    | Parsing, checking, SSA, the `Target` trait and the command line  |
| [faun-tiny-x86-64](targets/x86-64/src/lib.rs)              | Machine code, the assembly runtime and the ELF file              |
| [faun-tiny-cli](cli/src/main.rs)                           | The `tiny-core` command, which lists the targets that come with it |

[CORE.md](CORE.md) explains how the compiler works.

## Adding a target

A target can live in this repository or in another one. It implements the two
traits in [target.rs](src/target.rs). `Target::begin` starts an executable.
`Emitter::function` receives each function as [SSA](src/ssa.rs), and
`Emitter::finish` returns the bytes of the file.

The target also provides the runtime. SSA calls it for operations such as
allocating a list, sorting and reading standard input. `Inst` and `Host` in
[ssa.rs](src/ssa.rs) list these calls. The [runtime for Linux
x86-64](targets/x86-64/runtime) is written in assembly.

A command for the new target needs a short `main`. It can include the x86-64
target too, and `--target` then selects one.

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

```sh
cargo build --release --locked -p faun
COMPILER=target/release/faun FAUN_BLESS=1 cargo test --release -p faun-tiny-cli --test programs
```

[fuzz.py](fuzz.py) compares random programs with the full compiler.
[bench.py](bench.py) times builds and the programs they produce.
