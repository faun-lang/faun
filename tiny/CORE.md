# Building SSA directly

The file [fib.fn](cases/fib.fn) computes Fibonacci of the process argument
count plus eight. Without extra arguments, the program exits with status 34.
Two arguments give 89. The argument count includes the executable name.

On Linux x86-64 run from the Faun root with Rust 1.99.1.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny --bin tiny-core
target/release/tiny-core demand tiny/cases/fib.fn -o "$out/fib"
"$out/fib" a b
echo $?
```

Building tiny-core uses the workspace syntax crate and GNU `as` and
`objcopy` for the heap helpers. Compiling a Faun file needs a fresh
output path. The compiler writes the executable directly.
The earlier Hello World tools are separate binaries.

## Parsing on demand

Use `demand` for a single root. It tries the following path first.

1. The Faun lexer keeps 12-byte tokens in source order. The index walks
   back from each arrow over the parameter list to locate the definition.
   Newlines have no special meaning. A leading recursive type declaration
   uses the production parser.
2. Starting at `main!`, the first call to each function reserves consecutive
   type variables for its result and parameters and queues its body. Forward
   calls and mutual recursion share those slots. Each function is checked
   once. The queue also bounds stack use on long call chains.
3. The expression parser checks types and builds SSA blocks as it reads
   tokens. Branches pass their results to a join. Two constructor clauses
   can unpack a recursive value. Repeated, identical child expressions
   share their computed result with a retained reference. The ownership
   pass handles parameters and extracted fields.
4. The compiler emits each function into a private ELF image and reuses
   the SSA storage. It checks unused ranges with the production syntax
   parser, without checking their types. After all checks succeed it
   patches calls and writes the executable.

If a construct needs more information, `demand` discards the partial
image and runs `front-stream` from the original source. This preserves
diagnostics, specialization and optimizations such as recursive reader
fusion. The extra work can cost time on files with many unused functions
or late fallback. No compilation result is cached.

Use `ssa` to require the direct path. This mode gives a generic error if
the path declines a program. It also accepts multiple files in one
namespace, joined with newlines. It is useful for detecting fallback
when measuring throughput.

### Supported programs

The direct path handles monomorphic first-order functions with up to
64 arguments, decimal integers, `True`, `False`, `+`, `-`, `*`, comparisons,
parentheses, calls and `if … then … else …`. It limits expression nesting
to 128. The entry point can read `h.args!().size()` and exits with
`h.exit!(U8.wrap(expression))` or a literal byte. Machine arithmetic
wraps at 64 bits. Full Faun can give different numeric results.

One recursive type may have an empty tag and a tag with one to three
integer or recursive fields. The direct path supports exhaustive
two-clause matches on a single parameter. Self-recursive readers of owned
values, unresolved ownership, imports, annotations, callbacks and list
pipelines use the broader tiny front end. Arbitrary Faun programs still
require the stock compiler.

### Workers and measurement

`TINY_JOBS` ranges from 1 (default) to 64. The direct path and
`front-stream` are serial. The `parse` benchmark distributes whole files
among workers. `front-ssa` can distribute lowering for at least 256
reachable functions. Results keep source order.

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
identical code across worker counts. It rotates compiler order and uses
fresh processes, source directories, comments and outputs. The OS page cache stays
warm. Executable checks are outside the compile timer. The eight small cases
use one logical CPU. The generated scaling test uses 8,193 reachable functions
in 64 files, then checks the same program in a single file. The stock compiler
runs the small cases only. Runtime tests include process startup.

`TINY_TIME=1` prints cumulative nanoseconds through reading, parsing, checking,
lowering, ELF emission and file close, followed by the reachable function
count. On the direct path the parse timestamp includes lexing and
indexing. Checking and lowering both end after emitting all function
bodies. ELF emission then resolves addresses and adds runtime helpers.
File close does not wait for storage synchronization. The `parse`
subcommand times repeated parses of preloaded files. The separate
`syntax-bench` harness measures the full Faun lexer and validated parser
over preloaded source, including destruction of tokens and trees. Its
worker count applies to independent files. It leaves the stock CLI's
scheduling unchanged.

## Production syntax and demand-driven specialization

Both schedules use `faun_syntax` to parse one root file and its sibling
imports. In `front-ssa`, the compiler checks all reachable functions,
then lowers them to SSA and emits code. In `front-stream`, it lowers
and emits each specialization as soon as the body checks.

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
and general patterns still require the full compiler. See the recursive
values section for supported constructors. The prototype limits nested
checking to 256 expressions across calls and 128 guards per clause. Loading
and checking use one thread. In `front-ssa`, lowering can use `TINY_JOBS`.

With `TINY_TIME=1` and `front-ssa`, the first three cumulative nanosecond
readings end after reading the root, parsing all files including imports, and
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

The builder emits SSA blocks as it visits the callbacks.
Two block parameters carry the index and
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
against independent sums and rejects invalid programs. It compares the
code for `filter` with that for `keep_if` within each schedule.
It rotates the order of fresh processes on one
CPU, with fresh source files, cache directories and outputs. The OS page
cache stays warm. The three timed range programs each visit 8,000,240
elements. A separate generated program has 4,093 pipelines in 8,186
reachable functions. The harness times all three schedules on that program
and checks the results. In `front-ssa` rows of the CSV files, subtract
`check_ns` from `lower_ns` to get the time spent lowering.

## Finishing one specialization at a time

In [fixed.fn](stream/fixed.fn), the imported function `fixed` returns
three elements on either branch. Another import, `forward`, returns its
argument. The caller can use 3 as a loop bound even after the checker has
discarded both resolved bodies.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny --bin tiny-core
target/release/tiny-core front-stream tiny/stream/fixed.fn -o "$out/ssa"
```

The compiler registers a specialization before checking its body. This
gives recursive calls a function number. Once a body checks, the compiler
saves the result length if it knows it. The length can be a constant or
the length of a particular parameter. Callers substitute their own argument
for that parameter. If two branches disagree or a recursive call has no
summary yet, the caller reads the length at runtime. A known empty input
still evaluates its producer and skips the loop.

After emitting a function, `front-stream` releases its expressions and SSA.
The emitter patches local branches immediately. Calls and references to
literal data wait until final assembly. The output file is created only
after the whole check succeeds.

Streaming runs on one thread and keeps the parsed files, signatures,
summaries and unfinished callers in memory. In `TINY_TIME` output the
third and fourth timestamps coincide at the end of combined checking,
lowering and function emission. The fifth includes the final patching.
The two schedules can emit functions in different orders. Compare
executable behavior across schedules.

## Recursive values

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
A backward walk over SSA blocks moves the last use,
retains earlier uses and releases unused values on each branch. Opening
a unique cell transfers its children. Opening a shared one retains them.
The free list recycles cells until exit. The runtime traps on an invalid
count or a nonzero live cell count at exit.

Both schedules compute facts while the typed body is available. They can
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
Setting `TINY_MATERIALIZE` disables tree summaries, structural fusion and
the sharing rewrite. SSA ownership analysis remains active.

## Checking signatures and scheduling work

A signature immediately before a definition can specify concrete inputs,
a result and pure callback types. See [typed.fn](stream/typed.fn). The
supported types are `Bool`, `Nat`, `Int` and the local recursive type. Both
integer names use the same wrapping machine representation. This subset
does not implement generic constraints or effect signatures.

The checker reserves the result variable and function number before
checking callback signatures. Normally it finishes a demanded callee
immediately. In a deep chain with declared scalar results and no recursive
data type, it queues the remaining bodies and checks them before writing
the executable. That bounds the stack used by chains with such signatures.
Other programs still have a nesting limit. The streaming schedule reuses
one SSA builder and the emitter's scratch space across completed bodies.

To measure single-threaded throughput, run the following on Linux. The
harness uses a fresh process and output path for each build. It checks
the executable after stopping the timer. Each workload has two variants
with the same executable behavior. The second adds a checked signature
to every function in the balanced call graph. The harness prints rates
with and without counting the extra lines. The declared workloads
exercise fallback in `demand`. To repeat the static compiler measurements,
use the same Rust flags for each revision.

```sh
cargo rustc --release --locked -p faun-tiny --bin tiny-core -- \
    -C target-feature=+crt-static -C relocation-model=static -C codegen-units=1 \
    -C panic=abort -C strip=symbols
python3 tiny/throughput.py target/release/tiny-core /tmp/throughput.csv --runs 27
```
