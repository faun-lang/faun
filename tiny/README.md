# The new compiler

This compiler checks generic definitions with supported signatures and
checks concrete calls as it follows them from `main!`. It writes an executable
for macOS on Apple silicon, for Linux on x86-64 or arm64, or a WebAssembly module for
[WASI](https://wasi.dev). It supports
[part of the language](CORE.md#supported-programs).

```sh
cargo build --release --locked -p faun-tiny-cli
target/release/tiny-core run tiny/tests/programs/basics/fib.fn
target/release/tiny-core build tiny/tests/programs/basics/fib.fn
```

The Rust build includes the instructions for each target. Building Faun
programs needs no C compiler, external assembler or linker.

`run` compiles a program and runs it, `build` writes `./fib`, and `check` only
looks for errors. `test` runs every `expect` in a package. Below each one that is
false it writes [the value of every part](CORE.md#testing-expectations). The command line uses
[lexopt](https://docs.rs/lexopt), because setting up a larger parser such as
bpaf takes a noticeable part of the time to compile a small program.

`--target wasm32-wasi` writes `fib.wasm`, and `run` then needs
[wasmtime](https://wasmtime.dev). The module uses the first preview of WASI, and needs an
engine with tail calls and 128-bit vectors. A program can open files
in the folder where it runs. Directories, tasks, sockets and other programs are missing.
A recursion that is too deep ends with an error of the engine.

It has three kinds of crate.

| Crate                                                      | Contents                                                         |
| ---------------------------------------------------------- | ---------------------------------------------------------------- |
| [faun-tiny](src/lib.rs)                                    | Parsing, checking, SSA, the `Target` trait and the command line  |
| [faun-tiny-x86-64](targets/x86-64/src/lib.rs)              | Machine code and the ELF file                                    |
| [faun-tiny-aarch64](targets/aarch64/src/lib.rs)            | Machine code and the Mach-O and ELF files                         |
| [faun-tiny-wasm32](targets/wasm32/src/lib.rs)              | The WebAssembly module                                           |
| [faun-tiny-cli](cli/src/main.rs)                           | The `tiny-core` command, which lists the targets that come with it |

[CORE.md](CORE.md) explains how the compiler works.

## Adding a target

A target can live in this repository or in another one. It implements the two
traits in [target.rs](src/target.rs). `Target::begin` starts an executable.
`Emitter::function` receives each function as [SSA](src/ssa.rs), and
`Emitter::finish` returns the bytes of the file. A `Platform` in
[catalogue.rs](build/catalogue.rs) has the library of a target by its name. The compiler
refuses a program that uses a part of the library which that lacks.

[SSA](src/ssa.rs) calls helpers for operations such as growing a list,
sorting and reading standard input. All targets share the
[definitions](targets/runtime). Each target supplies its own instructions
for operations on words, system calls and entry to the program. The native targets
[generate the helpers](targets/primitives.rs) in one way, and
[WebAssembly](targets/wasm32/src/helpers.rs) in another.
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
[commands.rs](cli/tests/commands.rs) tests the command line, and compares failed
expectations with [what `faun test` writes](cli/tests/failures).
[programs.rs](cli/tests/programs.rs) also runs the full compiler's fuzzer regressions
with the argument and expected output from each .out file.
[refused.rs](cli/tests/refused.rs) checks the full compiler's examples,
warning cases and refusals. It keeps the path of the source file
so that imports still work. When a file has definitions but no `main!`, the
test adds a `main!` that only exits. Every definition in the file is then unused.

[accepted.txt](cli/tests/accepted.txt) names four differences in inference.
Three programs compile with a signature in the full compiler. Here the calls
give enough information to omit it. The fourth calls `pow` nine times.
Each power has the type of its base, so `neg` can decide the type of the
numeral at the start. The full compiler looks back at most eight calls.
The tests check the exact set of differences and the types that justify them.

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

[wasi.mjs](cli/tests/wasi.mjs) runs the programs for WebAssembly in Node.js 22. The
tests skip the programs that need what WASI lacks.

```sh
ulimit -s 130000
TARGET=wasm32-wasi RUNNER=$PWD/tiny/cli/tests/wasi.mjs cargo test --release -p faun-tiny-cli --test programs
```

## Comparing two versions

Run `just tiny-core` at the old revision and save `target/tiny/tiny-core`
as `old/tiny-core`. Run the same recipe at the new revision. On Linux it
links the compiler statically with musl. Startup time matters because
[bench.py](bench.py) starts a fresh process for each build.

With [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks)
beside this repository, compare build time, run time and memory on the
full inputs. Without `--full`, the script times the smaller inputs that
check the answers. Process startup can dominate those runs.

```sh
python3 tiny/bench.py programs target/tiny/tiny-core ../benchmarks --full --baseline old/tiny-core
```

On Linux, Cachegrind can count the instructions for each half of the
comparison. The first `I refs` count below includes compiler startup.
The second counts the program at the check size in `lru/program.toml`.
Use a fresh directory for each compiler. Replacing an existing executable
also costs instructions to check that the output path is safe.

```sh
work=$(mktemp -d)
valgrind --tool=cachegrind --cachegrind-out-file="$work/build" \
    target/tiny/tiny-core build ../benchmarks/programs/lru/main.fn -o "$work/lru"
valgrind --tool=cachegrind --cachegrind-out-file="$work/run" "$work/lru" 100000
```

Use `scale` to compare build times for large generated programs.

```sh
python3 tiny/bench.py scale target/tiny/tiny-core --baseline old/tiny-core
```

Put the results in the pull request.
