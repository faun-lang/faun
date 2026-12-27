# Arithmetic through two compiler paths

The file [fib.fn](cases/fib.fn) computes Fibonacci of the process argument
count plus eight. Without extra arguments, the program exits with status 34.
Two arguments give 89. The argument count includes the executable name.

On Linux x86-64 run from the Faun root with Rust 1.99.1.

```sh
out=$(mktemp -d)
rustc --edition 2024 -O tiny/src/core/main.rs -o "$out/tiny-core"
"$out/tiny-core" ssa tiny/cases/fib.fn -o "$out/fib"
"$out/tiny-core" barb tiny/cases/fib.fn -o "$out/other"
cmp "$out/fib" "$out/other"
"$out/fib" a b
echo $?
```

The compiler only needs Rust's standard library and a fresh output path.
The earlier Hello World tools are separate binaries.

## What runs

1. A lexer reads one token ahead. Names borrow the source. A loop over 16
   bytes makes a mask of identifier characters. On this x86-64 build LLVM
   generated packed byte comparisons and a bit scan. Short tails use the
   scalar predicate. Each file has its own expression arena.
2. The checker indexes definitions and queues `main!`. The first call to
   a function creates type variables for the parameters and result, then
   queues its body. All calls constrain the same variables. This works for
   mutual recursion without recursing into callees in the checker. All files
   must parse and have unique function names. Unreachable bodies can have
   type errors.
3. Both paths visit the same resolved tree. The `ssa` builder emits basic
   blocks and passes each arm's result to a join. The `barb` builder first
   records let bindings, nested matches and returns on a tape, then consumes
   the tape into the same SSA builder. This models Barb's structure for
   these expressions. It omits general constructors and optimization passes.
4. The native emitter writes ELF bytes directly. It saves live registers
   across calls, reuses frames for eligible tail calls and bounds inlining
   of small recursive functions. Calls with more than five parameters pass
   extra arguments on the stack.

## Supported programs

One namespace across the source files. Each definition has a single clause
with named parameters and an expression body. The subset has nonnegative
decimal literals, `True`, `False`, arithmetic with `+`, `-`, `*`, comparisons,
parentheses, calls, and `if … then … else …`. Expressions have a depth limit
of 128. Only the entry point may read `h.args!().size()`. It ends with
`h.exit!(U8.wrap(expression))` or a literal byte exit. Identifiers are ASCII.

All numbers use signed 64-bit machine arithmetic with wrapping overflow.
Full Faun numeric inference and unbounded arithmetic can give different
results. Functions are monomorphic. There are no imports, annotations,
closures, general effects, containers or pattern matching in the input.
The tests cover a common subset. Arbitrary Faun programs require stock Faun.

## Workers and measurement

`TINY_JOBS` sets the worker limit, from 1 (default) to 64. Workers take
files or batches of functions as they become free. Results keep source
order. Lowering starts workers at 256 reachable functions. Checking and
emission are serial. A single input of at least 128 KiB can split at
newlines. The subset has no multiline literals. If a chunk fails to parse
as complete definitions the compiler retries the whole source.

```sh
cargo build --locked --release -p faun-tiny --bin syntax-bench
cargo test --locked --release -p faun-syntax -p faun-tiny
set -- -C target-feature=+crt-static -C relocation-model=static -C strip=symbols
cargo rustc --release --locked -p faun --bin faun -- "$@"
cargo rustc --release --locked -p faun-tiny --bin tiny-core -- "$@"
python3 tiny/core.py target/release/faun target/release/tiny-core "$out/results" --runs 100
target/release/syntax-bench 10 4 tiny/cases/*.fn
```

`core.py` compares output across inputs, checks type errors and verifies
identical code across paths. It rotates compiler order and uses fresh
processes, source directories, comments and outputs. The OS page cache stays
warm. Executable checks are outside the compile timer. The eight small cases
use one logical CPU. The generated scaling test uses 8,193 reachable functions
in 64 files, then checks the same program in a single file. The stock compiler
runs the small cases only. Runtime tests include process startup.

`TINY_TIME=1` prints cumulative nanoseconds through reading, parsing, checking,
lowering, ELF emission and file close, followed by the reachable function
count. File close does not wait for storage synchronization. The `parse`
subcommand times repeated parses of preloaded files. The separate
`syntax-bench` harness measures the full Faun lexer and validated parser
over preloaded source, including destruction of tokens and trees. Its
worker count applies to independent files. It leaves the stock CLI's
scheduling unchanged.
