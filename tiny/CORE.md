# Arithmetic through two compiler paths

The file [fib.fn](cases/fib.fn) computes Fibonacci of the process argument
count plus eight. Without extra arguments, the program exits with status 34.
Two arguments give 89. The argument count includes the executable name.

On Linux x86-64 run from the Faun root with Rust 1.99.1.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny --bin tiny-core
target/release/tiny-core ssa tiny/cases/fib.fn -o "$out/fib"
target/release/tiny-core barb tiny/cases/fib.fn -o "$out/other"
cmp "$out/fib" "$out/other"
"$out/fib" a b
echo $?
```

Building tiny-core uses the workspace syntax crate and GNU `as` and
`objcopy` for the heap helpers. Compiling a Faun file needs a fresh
output path. The compiler writes the executable directly.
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

## Production syntax and demand-driven specialization

Use `front-ssa` or `front-barb` with one root file. Both modes use
`faun_syntax`, read sibling imports, and pass the same resolved expressions
to the two lowerings described above.

```sh
cargo build --release --locked -p faun -p faun-tiny --features faun-tiny/barb
out=$(mktemp -d)
TINY_TIME=1 target/release/tiny-core front-ssa tiny/semantic/main.fn -o "$out/example"
python3 tiny/semantic.py target/release/faun target/release/tiny-core
target/release/semantic-bench tiny/semantic/main.fn
```

In [the example](semantic/main.fn), `ops` exports `identity` and `apply`.
Checking starts at `main!`. The compiler makes two copies of `identity`,
one for integers and one for Booleans. It specializes `apply` once for
`increment` and once for `double`. Each copy calls its target directly and
takes only the integer argument at runtime. The entry, `score` and the two
callbacks bring the total to eight functions. Guards and short-circuit
Boolean operators become conditional expressions.

Each source definition keeps its list of instances. A call with the same
argument types and callback targets reuses the instance. A recursive call
can constrain its result before the body finishes. Import names and
exports are checked in every loaded file. Only reachable bodies are checked.

This experiment accepts a subset. Use explicit sibling imports such as
`import ops {apply}`, exported functions with a single clause, named
parameters, and named callbacks. The integer and Boolean rules are those of
the tiny compiler. General packages, written signatures, escaping lambdas,
data declarations and general patterns still require the full compiler.
The prototype limits nested checking to 256 expressions across calls and
128 guards per clause. Loading and checking use one thread. Lowering can
use `TINY_JOBS`.

With `TINY_TIME=1`, the first three cumulative nanosecond readings end
after reading the root, parsing all files including import reads, and
checking and specializing reachable functions. The next three end after
lowering, building the image and closing the output. The last number is
the number of emitted functions.

`semantic-bench` measures the existing full compiler separately. It prints
four CSV fields. The first three are elapsed nanoseconds for library setup
through resolution and desugaring, type checking, and lowering through
unoptimized Barb. The last stage includes monomorphization, callback
lowering, resource checks and pattern compilation. The fourth field is
the number of Barb functions.

## Filter, map and sum

[double.fn](fusion/double.fn) doubles every positive number and sums the
results. [literal.fn](fusion/literal.fn) calls the same function on a list
with duplicates, zeroes and negative numbers.

```faun
result(xs) -> xs.keep_if(|x| x > 0).map(|x| x * 2).sum()
```

The shared frontend recognizes these methods by name. The checker records each
operation and its callback in the resolved tree. A range travels as its
exclusive bound. A literal list travels as a pointer to a length and signed
words in the read-only image. Calls with different representations get
separate instances of the same function.

[The fusion routine](src/core/lower/fusion.rs) walks from the sum back to
the source, then visits callbacks in source order. A map substitutes its
result for the next element. A filter branches around the remaining work.

- `front-ssa` emits SSA blocks directly as it visits the callbacks.
- `front-barb` records a fold, bindings, matches and returns first. A second
  walk translates those structured terms to SSA.

Both use the same loop builder. Two block parameters carry the index and
running sum. A failed test passes the old sum to the next iteration.
A successful test passes the sum plus the mapped value.

The experiment supports up to 128 operations ending in `sum()`. A callback
can be a named function or a unary lambda that reads scalar parameters.
The prototype also accepts `filter` as an alias for `keep_if`. It assumes
pure, terminating callbacks and signed 64-bit arithmetic. It cannot return
an intermediate mapped list or infer fusion from arbitrary library bodies.

```sh
cargo build --release --locked -p faun -p faun-tiny
python3 tiny/fusion.py target/release/faun target/release/tiny-core "$out/results" --runs 21
```

Use `--runs 0` for correctness checks alone. The harness checks exit codes
against independent sums, compares both tiny images byte for byte and
checks invalid programs. It rotates the order of fresh processes on one
CPU, with fresh source files, cache directories and outputs. The OS page
cache stays warm. The three timed range programs each visit 8,000,240
elements. A separate generated program has 4,093 pipelines in 8,186
reachable functions. The harness times both tiny paths on that program
and checks the resulting images. Subtract `check_ns` from `lower_ns` in
the CSV files to get the time spent lowering.

## Finishing one specialization at a time

In [fixed.fn](stream/fixed.fn), the imported function `fixed` returns
three elements on either branch. Another import, `forward`, returns its
argument. The caller can use 3 as a loop bound even after the checker has
discarded both resolved bodies.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny --bin tiny-core
target/release/tiny-core front-stream tiny/stream/fixed.fn -o "$out/ssa"
target/release/tiny-core front-stream-barb tiny/stream/fixed.fn -o "$out/barb"
cmp "$out/ssa" "$out/barb"
```

The compiler registers a specialization before checking its body. This
gives recursive calls a function number. Once a body checks, the compiler
saves the result length if it knows it. The length can be a constant or
the length of a particular parameter. Callers substitute their own argument
for that parameter. If two branches disagree or a recursive call has no
summary yet, the caller reads the length at runtime. A known empty input
still evaluates its producer and skips the loop.

Both streaming modes emit code as each body finishes. `front-stream`
builds SSA directly. `front-stream-barb` goes through structured terms
first. Each mode then releases that body's resolved expressions and SSA.
The emitter patches local branches immediately. Calls and references to
literal data wait until final assembly. The output file is created only
after the whole check succeeds.

Streaming runs on one thread and keeps the parsed files, signatures,
summaries and unfinished callers in memory. In `TINY_TIME` output the
third and fourth timestamps coincide at the end of combined checking,
lowering and function emission. The fifth includes the final patching.
The two schedules order functions differently. Compare the two IR paths
within a schedule when checking for identical executable bytes.

## Recursive values on the streaming paths

[update.fn](adt/update.fn) copies one root-to-leaf path while retaining
the old tree. It sums both versions. [irregular.fn](adt/irregular.fn)
combines two different traversals of an uneven tree.

Each program may declare one local monomorphic sum type with one empty
constructor and one constructor taking one to three integer or recursive
fields. Match the first argument with two consecutive exhaustive clauses.
Fields can bind names or use `_`. There are no nested patterns or owned
callback captures. The same wrapping machine arithmetic as above applies.

An empty value is zero. Nonempty values use 32-byte cells allocated from
64 KiB mappings. Each cell stores a reference count and a child bitmap.
A backward walk over structured terms or SSA blocks moves the last use,
retains earlier uses and releases unused values on each branch. Opening
a unique cell transfers its children. Opening a shared one retains them.
The free list recycles cells until exit. The runtime traps on an invalid
count or a nonzero live cell count at exit.

Both paths compute facts while the typed body is available. They can
summarize uniform trees and chains, combine small pure constructor recipes
with readers, and share identical children in uniform binary trees.
An additive fold can visit identical child pointers once. Unrecognized
shapes use the heap. Earlier function bodies have already been emitted,
so unused machine code can remain in the executable.

With a release build of stock Faun, Python 3 and a C compiler for the
process timer, run from the repository root on Linux x86-64.

```sh
out=$(mktemp -d)
stock=target/release/faun
tiny=target/release/tiny-core
python3 tiny/adt.py "$stock" "$tiny" "$out/default" --runs 33
TINY_MATERIALIZE=1 python3 tiny/adt.py "$stock" "$tiny" "$out/heap" --tiny-only --runs 13
python3 tiny/adt.py "$stock" "$tiny" "$out/scale" --tiny-only --levels 13 --runs 27
```

Use `--runs 0` for correctness checks. The harness rotates order on a
single CPU, runs fresh compiler processes with new source paths, comments,
cache directories and outputs, and checks exit status and output streams.
It compares the two tiny executables byte for byte for the hand-written
cases. Setting `TINY_MATERIALIZE` disables tree summaries, structural fusion
and the sharing rewrite. Both ownership analyses remain active.
