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
`objcopy` for the heap and host helpers. Compiling a Faun file needs a fresh
output path. The compiler writes the executable directly.
The earlier Hello World tools are separate binaries.

## Parsing on demand

Use `demand` for native builds. It accepts one root with sibling imports
or multiple inputs joined with newlines in one namespace. It checks
unused syntax and skips type checking unreachable definitions.

1. The loader keeps one array of 12-byte tokens per file. The grammar
   reads leading imports and exports, leaving bodies for the index.
   Interleaved directives require a full module tree. The index records
   definitions, signatures and type layouts and links the imports.
2. Starting at `main!`, each new combination of definition, argument types
   and callback targets gets a result type and a place in the work queue.
   Recursive calls can use the result before its type is known.
3. The checker reads the tokens of each reachable body and emits SSA.
   A failed guard can continue into the next clause, which binds its own
   names to the same arguments. Branches pass values to a join.
4. As the checker reads a list pipeline it builds one SSA loop. It
   inserts ownership operations once the body is complete.
5. The compiler emits each function into a private ELF image and reuses
   the SSA storage. It finishes any outstanding type checks, patches
   calls and writes the executable.

### Emitting values from the grammar

The syntax parser and the native checker use the same expression loop.
In `x + y * z` the loop reads the right operand of `+` through the end
of the multiplication. The syntax parser adds a node to the tree. The
native checker returns a value number and a type. It can open a block
before reading the right side of `&` or `|` for short-circuit evaluation.

The shared loop handles precedence and dispatches `if`. The native checker
still reads operands, calls, guards and patterns. Each specialization
reads its own body. The compiler needs the argument types and callback
targets before it can choose instructions.

### Which types reach SSA

For `n - 1` the checker chooses saturating subtraction when it knows
that `n` is a natural number. The instruction records `NatSub`.
The emitter can select the machine instructions from that operation
alone. Floating-point addition and unsigned comparisons work the same
way.

The checker carries a value number and a type together while reading
an expression. It checks argument types, joins and recursive results.
Each SSA value names one machine word and indexes one byte in a
parallel array. That byte is the checker's own type number, so `Int`
and `U64` stay apart. A record carries a bitmap of pointer fields and
the update pass tracks which calls can return an alias of their input.

In `f(0) == f(1)`, the checker can finish the caller before it knows
that `f` returns an `F64`. It keeps the pending value numbers and their
type variables together. If any remain unresolved at the end of the
caller, the checker saves its SSA and follows the first newly queued
callee. It retries the pending entries as callees finish and reuses a
spare SSA buffer. Other functions keep their queue order. Chains and
cycles can keep bodies until the queue empties.

The [builder](src/core/builder.rs) uses three modes to resolve a value's
representation. In `Defer` it waits for any missing type that could
change an instruction. In `Initializer` it must settle arithmetic before
assigning a global slot, so it binds unconstrained numerals to `Nat`.
In `Final` it marks calls that still have no result type as never
returning.

An unknown integer can already travel through a call in one machine
word. Arithmetic may still need its sign and width. The builder marks
the inputs and outputs of binary instructions and large literals in a
64-bit mask. It can then finish an unrelated parameter without waiting
for that arithmetic. Value numbers 64 apart share a bit, so a long body
can still wait on more types than necessary.

The emitter uses the resolved operand type to select the comparison.
For doubles, `compare_f64` in [host.s](src/core/host.s) orders negative
zero below positive zero and treats all NaNs as one value above infinity.
Branches and comparisons that produce a Boolean use the same flags.

The [verifier](src/core/verify.rs) runs only in tests, where it can look
at every function of a program at once. It checks that each value has one
definition and that every path to a use passes through it. The builder
emits loop headers before their bodies. At a join the verifier intersects
the definitions on incoming forward edges. It checks that each back edge
still has every definition available on entry to the loop. A jump must
pass as many values as its target takes, with types that fit. Each
instruction, call and runtime routine must get operands of the right type
and return the right one. A machine word such as a `U32` or a length can
be used as an `Int` or a `Nat`. An `Int` can't be used as a word without a
conversion, because it can point to a larger number. Run it on another
source tree with
`CASES=../benchmarks/programs cargo test --release --locked -p faun-tiny --bin tiny-core verify:: -- --nocapture`.
It checks programs that compile. Use `benchmarks.py --census` to
check coverage separately.

[fuzz.py](fuzz.py) generates random programs from the part of Faun that
tiny-core supports. It builds each one with both compilers, compares the
results on five inputs and shrinks any program that differs. Its numbers
include values around 2^61 and up to 10^25. About 10% of the programs use
something that tiny-core rejects.

```sh
python3 tiny/fuzz.py target/release/faun target/release/tiny-core --seed 0 --count 1000 --save "$out/random"
CASES="$out/random" cargo test --release --locked -p faun-tiny --bin tiny-core verify::
```

### Choosing which bodies to parse

In Primes, the syntax parser reads the signature of `strike` because
it mentions `List(Bool)`. The checker reads both clauses directly into
SSA. The index can read signatures like `(Nat, Nat) -> Nat` on its own.

The index walks back from arrows and guards to identify heads. It counts
nested delimiters so a comma inside `{x, y}` or `[x, *xs]` does not start
another argument. The checker can unpack a record and check operator
precedence while building SSA. It uses the syntax crate's rule for when
two operators need parentheses. Constants, type declarations, list
patterns, `is` and early returns still go through the grammar. Other
functions in the same file can defer their bodies.

The index keeps the deferred definitions together at the start of the
file's definition array. The syntax parser skips runs of those bodies, adding
the remaining definitions and lambdas after them. A zero in the table
of first specializations identifies an unused definition. After checking,
the parser visits any unused deferred bodies. The scan flags character,
string and decimal literals for validation. Non-ASCII source also needs
a check for directional controls, including in comments. If the checker
fails, the parser checks all the syntax so the first syntax error takes
priority.

Simple blocks can bind and shadow locals directly in SSA. The index
tracks the nesting depth at an argument lambda's opening bar. The next
comma or closing parenthesis at that depth ends the body. When a body
needs a syntax tree, the grammar reuses storage in batches of about
2,048 tokens. The index merges the two sets of spans in source order.
The checker finds a lambda by binary search. An ignored lambda sends
its enclosing body back through the grammar for syntax checks.

A lambda that captures locals passes their values as extra arguments.
Only lambdas passed as arguments get an entry in the closure table.
Each entry points into one array of captured names and types. The checker
binds those names as it creates the extra SSA parameters. If another
specialization captures different types or callback targets at the same
location, it gets another definition number pointing to the same source.
A single lambda supports up to 256 capture variants.

For a wrapper like `apply(f, x) -> f(x)`, the first specialization
records the callback position. Later calls can pass the arguments
directly to the target, moving its captures after the ordinary arguments.

The compiler uses full syntax indexing when it cannot identify boundaries,
including some files with list patterns or type declarations. There is
no expression IR between the checker and SSA. A failed check ends the
build after syntax diagnostics.

The old strict schedule shared the same checker and emitter. For independent
checks, [the token mutation test](src/core/oracle.rs) compares demand with
the full syntax parser, including edits to unused code. The Python suites
compare executable behavior with a separate stock Faun build.

### What stays live

On x86-64 a definition occupies 20 bytes. Its token positions and signature
offset are 32 bits. The parameter count is limited to 65,535. Each file
stores its signatures as one array of 8-byte types. Parameters precede the
result. A callback refers to another run in the same array. Generic variables
have local numbers in order of first use.

The checker gives scalars, records and each level of lists the same
order of type tags. Adding one stride wraps an element in a list.
Subtracting it recovers the element. Text, ranges and empty lists have
separate tags.

The first call registers its argument types directly. Later calls use
the definition number to find that instance. The checker computes keys
as it compares arguments and shares one table for extra specializations.
An instance occupies 16 bytes, an argument 12 and a type variable 8.
Global names borrow source slices and locals use a short reverse scan.

Values, blocks and functions have separate 32-bit [index types](src/core/ssa.rs).
The entry block's parameters are the function's, and a jump passes a value
for each parameter of its target. A [builder](src/core/builder.rs) emits
the instructions and closes the blocks. It also holds the types that are
still undecided and the edits for reference counts. The back end reads
only the finished function.

Each SSA instruction occupies 16 bytes, or 24 with its result number.
Calls, constructors, jumps and returns refer to a run of the function's
operand array by its start and length. Calls to runtime routines have
their own instruction. Numeric literals for lists live together in a separate
array. Nested calls push their inputs onto one scratch stack. Up to four
logical argument types fit in a local array. Wider calls borrow a reusable
vector. Each 32-byte block holds a range in the function's instruction
array. Ownership analysis records where to insert retains and releases,
then appends the revised blocks and redirects their ranges. List updates
remove redundant copies in a backwards scan. The next function reuses
the buffers. The emitter keeps literal bytes together. Each unresolved
call stores its target in the displacement field, so only a four-byte
patch position needs to live outside the image.

### Supported programs

`syntax` runs the full production parser and prints each path, token count
including EOF and top-level item count. Use it to distinguish grammar
coverage from support for compiling the reachable code.

The checker reads scalar constants at their use sites. The program
evaluates reachable computed constants once at startup and saves each
result in a stack slot. The checker rejects dependencies it cannot
order. Numeric list literals can live in the executable. An update
copies a list from either source before the first write.

The direct path supports named functions and callbacks, pure signatures with
some type variables, local bindings, guards, conditional returns, decimal and
hexadecimal integers, Booleans, arithmetic, shifts, comparisons,
short-circuit `&` and `|`, parentheses, calls and `if … then … else …`. The entry can read `h.args!().size()` and
exit with `h.exit!(U8.wrap(expression))` or a literal byte. `Int` and `Nat`
have no size limit, as in full Faun.

A program can declare several [data types](#data-types), with or without type
parameters. General packages, effects, escaping lambdas and the library's `Map`,
`Set` and `SortedMap` still require the stock compiler.

### Library facts and user definitions

For `List.range(n).map(f).size()`, direct SSA reuses `n` after the
loop. Inserting a filter can change the result length, so the checker
then emits a load. In either case the program still evaluates `f`.

Cargo reruns [the build script](build.rs) when a file under `library`
changes. It parses each common, float, shared target and Linux x86-64
source once. The [catalogue](catalogue.rs) uses the prelude imports and
data declarations to find the type and constructor names for native
representations. It packs the library clauses, signatures, lambda spans
and facts into the compiler. Each entry gives the slot for its index.
A cold compile fills that slot on the first ordinary call and appends a
reference to the same file list used for program sources. It reads no
library files and writes no cache.

For a supported pure method, the checker can call the Faun definition
directly. It lexes just the requested clauses and uses their precomputed
index. It checks private helpers and callbacks as needed. These functions
use the same SSA builder as user functions. The compiler finishes the
callee first when its result determines the representation at the call
site. There is no separate evaluator for arithmetic methods.

The [recognizers](intrinsics.rs) check the bodies of operations with
a native implementation. For example, `List.range` calls a helper.
The checker uses the length alone to represent the result only when
the helper starts at the given value and advances by one. The caller
must pass zero as the starting value. Renaming either function leaves
the optimization available. Changing the step to two disables it.

The same rules recognize `map`, `keep_if` and `fold` in a program.
For example, this function can use the loop for `List.map`.

```faun
change : (List(a), a -> b) -> List(b)
change([], _) -> []
change([x, *xs], g) -> [g(x), *change(xs, g)]
```

At build time each rule becomes a sequence of token kinds and binding
slots. For user functions the index tries these rules when it joins
clauses of the same name with a pattern in the first head. It checks
the token count on each side of the clause boundary before comparing
tokens. The [matcher](src/core/shape.rs) lets each clause use its own
parameter names. The recursive call must name the same function and
use each binding in the position the rule specifies.

A match puts an operation in a spare byte of the definition. A further
clause clears it. An unused definition can get a tag, but it gets no
SSA or native code. Every call reads the same tag. The checker compares
generic variables before specialization can give them the same machine
type. It accepts an omitted signature. More specific signatures and
different bodies take the ordinary call path. The
[traversal tests](traversals.py) compare whole executables and check
changed definitions against stock.

Other operations still need a specific implementation, including indexed
access followed by `ok_or`, sorting by integer keys, flattening and sums
over a generic zero.

Some floating-point and host operations
still depend on specific lower-level helpers. The compiler assumes the
current module layout, constructor order, host record fields and language
operator conventions. It does not verify the entire dependency graph or
support arbitrary user packages as a replacement for the prelude.

```sh
target/release/tiny-core library
target/release/tiny-core library List.map
target/release/tiny-core library Nat.distance
target/release/tiny-core library Nat.gcd
```

An entry records the signature when available, arity, clause count,
number of callback parameters and number of expressions in the clauses.
Purity comes from the arrow in a signature. For the two declarations
without signatures, the build checks the name for a trailing `!`.
Purity gives no guarantee of termination. Both `Nat.distance` and
`Nat.gcd` use their ordinary Faun definitions. The build does not type
check or compile the entire library. A catalogue entry marked
`ordinary body` means its source is available. It does not certify that
the current checker can lower it.

The general clause path supports empty, singleton, head and suffix
list patterns, wildcards, Boolean tags, zero and successor. A nonzero
integer literal needs an irrefutable fallback. It tracks coverage for up to six
argument positions. List patterns can project several arguments after
testing their lengths. Taking a tail or constructing a nonempty list
copies words. Repeatedly taking tails can therefore use quadratic time
and space outside the recognized loops.

To compare outputs with stock and test changes to the library, run the
following after building both compilers.

```sh
python3 tiny/traversals.py ../faun/target/release/faun target/release/tiny-core
python3 tiny/rebuild.py ../benchmarks
```

The last command creates a private Cargo workspace, builds the original
compiler, renames library declarations and rebuilds. It compares the
catalogues and generated executables. A third build tests changes to
the bodies. Omit the benchmark path to run just the library checks.

### Unchanged benchmark programs

With a checkout of [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks)
beside this repository, run the following from the Faun root.

```sh
cargo build --release --locked -p faun-tiny --bin tiny-core
(cd ../faun && cargo build --release --locked -p faun --bin faun)
stock=../faun/target/release/faun
tiny=target/release/tiny-core
"$tiny" syntax ../benchmarks/programs/*/main.fn
"$tiny" demand ../benchmarks/programs/primes/main.fn -o "$out/primes"
"$out/primes" 1000
python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks --census
python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks
python3 tiny/text.py "$stock" "$tiny"
python3 tiny/lists.py "$stock" "$tiny"
python3 tiny/data.py "$stock" "$tiny"
python3 tiny/ownership.py "$stock" "$tiny"
```

Here `../faun` is a separate checkout of main. The census prints the
first failure for each root, with a caret at the reported byte offset.
The output checks compare 40 unchanged programs with stock Faun on
small inputs. Those stop at eight for Deriv, Fannkuch Redux and N-Queens,
which take many times longer for each larger size. The checks also compare the
saved answer at each program's check size. For stdin programs the harness calls the benchmark
repository's input generator. Use `--programs` to select a subset
and `--full` to add full-size inputs. Some programs can use much
more memory at full size. See [measurements](MEASUREMENTS.md).

An entry can read a decimal argument with
`get`, `try_map(Nat.from_utf8)`, `ok_or` and print integer or fixed-point
interpolations. Fixed precision takes a literal from 0 through 255.
`host.run!` appends a newline. Direct host calls can print text and
write a list of bytes to standard output.

Shortest Path reads a list of bytes with `host.run_stdin!`. Run Length,
Edit Distance and Sudoku use `host.stdin.map_lines!`. Both paths use an
8 KiB buffer. The line reader strips LF or CRLF, validates UTF-8 and
accepts a final unterminated line. Each line's temporary allocations
can be reclaimed after writing the result. Output errors terminate the
process. General I/O error handling remains unsupported.

A string uses the same storage as its UTF-8 byte list. Converting it to
bytes preserves any aliases. Splitting a string produces a list of strings.
The checker can bind a fixed number of elements in an `is` expression
with a fallback arm. A restricted `Result` with one possible error can
carry a natural number, a word list or a record in one register. A pair
can use two registers when its first component is a pointer. All bits
set in the first register represents the error.

### Arrays and fold state

A range travels as its exclusive bound through inferred calls. A concrete
list parameter can require materializing the elements. Other numeric
lists use a length and one machine word per element. The checker builds
loops for `map`, `map2`, `keep_if`, `keep_while`, `fold`, `fold_right`,
`running_fold`, `flat_map`, `map_with_state`, `count`, `find_index`, `any`,
`all`, `try_fold` and `times`. A fold over zipped lists stops at the shorter
length. A fallible fold stops on the first error. A lambda in a traversal
can use loop parameters directly. A named helper gets its own body.
Maps and filters can share a loop with each other and a final sum.
A `get`, `first` or `last` followed
by `ok_or` selects the fallback when the index is outside the list.

Local pairs and tuples name consecutive entries in a [field
buffer](src/core/front/pairs.rs). Each entry gives an SSA value and
its type. A group stores its width at the first field. For example,
`(a, (b, c))` has widths `3, 2, 0` and `(a, b, c)` has `3, 0, 0`.
Destructuring and branch joins can tell them apart without building a
tree. A lambda fold takes one loop parameter per field, so a step can
swap two inputs. Calls pass pairs as two arguments and return the
components in `rax` and `r14`. A function can return a longer tuple of
one scalar type in an array. The caller reads out the fields.

The index assigns up to 2,048 record layouts across the package. Each has
up to 14 word-sized fields. Aliases can share a layout. A nominal
wrapper gets its own layout and method scope. A record literal evaluates
its fields in source order and stores them in declaration order. A spread
reads only the missing fields. An ambiguous layout can fail compilation.

A list of records stores one pointer per element. Numeric, Boolean and
record lists nest up to four levels. Each level has the same sequence
of type tags, so adding or removing one level takes a fixed offset.
All concrete SSA representations still fit in one byte. Boolean lists
now use one word per element and share the ordinary list operations.
The checker stores a list's known length and any constraint on its leaf
type together, keyed by SSA value. A record needs per-field constraints
only while its types are open.

Sorting by integers uses stable bytewise passes over indices. If a key is
outside `-2^61..2^61`, it merges sorted runs of indices instead.

### Who can update a list

Dijkstra keeps its distances and heap in a record. A step can replace one
entry in each list. Copying both lists at every step makes the cost of
one update depend on the size of the graph.

The [ownership check](src/core/front/update.rs) starts with defensive
copies. It checks which arguments and results can share storage, then
walks the blocks backwards to find final uses. It tracks the first 128
SSA values. Higher values keep their copies. A loop borrows its captures
for the entire body. A loop parameter can own a buffer when both the
initial value and the value on the back edge give it exclusive access.

A function can take a list and an element of the same list. The element
cannot contain the outer list because the checker closes each record
layout before use. Transferring the outer buffer leaves the elements
shared. A prefix can reuse that buffer by changing its length. When
several scalar lists enter a transformer, the checker records which ones
it only reads. Callers can omit those copies. Concatenation can extend
a private left input when its capacity suffices.

Two scalar lists of distinct types can travel together through a fold.
For a record the check requires distinct list types, each containing
scalars or records of scalars. The other arguments must rule out aliases
to those buffers. Each field of the incoming record has one SSA value,
so a later read through the record also keeps that field alive. The
compiler keeps copies when a buffer escapes to another aggregate.

For a table of initially empty rows the compiler can recognize a chain
of checked updates that each append a scalar to one row. A straight-line
update emits three blocks and writes back to the index it read. The
checker counts these updates as it emits them. If they account for all
the branches in the loop, it checks that no old row or table escapes.
The fold copies the table once and retains each changed row.

### Reclaiming loop allocations

For an array or record accumulator the compiler saves the allocation
list before entering the loop. The next state keeps reachable records
and arrays alive. Four bits per field describe the number of list
layers and whether they end in records. The runtime follows these
pointers and marks their links before walking back to the checkpoint.

For a record of independent lists the runtime can keep the list buffers
and all recently allocated records of scalars. This saves a walk over
the heap for each edge in Dijkstra. It traces the contents instead when
more than one allocation per 32 mutable list elements has accumulated
since the checkpoint. An `each!` loop that only prints can reclaim
temporary storage after each iteration.

Records and arrays of up to 125 words share 4 KiB pages by size and
reuse free slots. Short arrays round up to a power of two including the
header. Larger arrays use separate mappings and can reuse one of the
same size. The [collector](#collecting-garbage) frees what loops leave
behind.

Reference-counted cells and large integers share a [word
arena](src/core/heap.s). When it fills, the allocator maps at least
1 MiB.

Large integer formatting borrows the end of the arena for decimal
digits. Interpolation allocates the destination first so the digits
survive until they have been copied into the string.

The prototype lacks general closures. Ownership of nested aggregates
depends on the shapes above.

### Integers

An `Int` or a `Nat` between `-2^61` and `2^61` is stored as a machine word.
A larger one points to its 64-bit digits, with its sign in the four highest
bits of the pointer. To add two numbers, the program adds the words and
tests whether the result is in range. Adding anything to a pointer gives a
result out of range, so this test also covers the operands. When it fails,
code after the end of the function calls a routine in
[big.s](src/core/big.s). The emitter omits the test when the operands are
known to be small, such as a list length plus one. It also omits the test on
a sum that is only used as a list index, as in `xs.get(k * n + j)`, because
an index out of range is past the end of the list.

The program reclaims large numbers only when it exits. A loop that
computes many of them can use a lot of memory.

`Int`, `Nat` and each machine word are separate types, also inside lists and
records. `2 - 5` is 0 for a `Nat` and -3 for an `Int`. The type of a numeral
can be decided by a later callee. In [late-integer.fn](cases/late-integer.fn),
`signed` makes an earlier subtraction signed. For arithmetic in ordinary
functions the checker waits for the queue to empty before defaulting to
`Nat`. Constant initializers settle their dependencies immediately.
With `Shape = {count: Nat, delta: Int}` declared, the record
`{count: 0, delta: 0}` only becomes a `Shape` when it is used as one.

Some programs that stock Faun accepts don't compile. A function without a
signature can't take the same numerals as both `Nat` and `Int`. A record
of numerals can need a declared type when it is passed to such a function.

For a pure unsigned recurrence whose step combines earlier values with
wrapping arithmetic, the emitter can keep a bounded window of results
in registers. Other functions use the ordinary call sequence.

The [emitter](src/core/native.rs) walks each function once, from its last
instruction to its first, and writes machine code from the end of the
image towards the start. A forward jump therefore knows its distance and
can be short. Only jumps back and calls to unfinished functions need
patching.

The same walk [assigns registers](src/core/native/homes.rs). The first
use it meets is the last to run, so it takes a free register there and
frees it at the definition. A pure instruction whose result nobody has
used yet is skipped. When no register is free the value gets a stack slot.
The emitter decides once before writing the function whether it needs
a frame. It reserves one for loops, stack arguments and bodies with
more values than available general registers.
At the end of a loop one backward scan of its blocks finds homes for
the values it reads from outside. Eight registers of each class stay
free for values that the loop computes. Once only those are left the
values from outside get slots. An instruction can often read a slot
directly, but a result that lives in a slot takes extra copies on
every step.

Calls pass the first five words in general registers. The caller saves
the registers that are in use, including XMM registers across Faun calls.
A tail jump, including a jump to the same function, shuffles arguments
into their ordinary incoming locations and discards the current frame.

### Checking changes

Run the workspace formatter and lint the prototype and its syntax parser,
including their tests and build scripts.

```sh
cargo fmt --all -- --check
cargo clippy --locked -p faun-tiny -p faun-syntax --all-targets -- -D warnings
cargo test --release --locked -p faun-tiny -p faun-syntax
```

The workspace limits functions to 40 lines by Clippy's count. To follow
a list operation, start at `sequence_call` in
[loops.rs](src/core/front/loops.rs). For a traversal, `pipeline` builds
one loop. `Input` describes the lists and the bound, and `Loop` holds
the block, accumulator and storage that a step can reclaim.

### Measurement

Builds use one thread. The `tiny` profile and static linking make tiny-core
itself faster. A small program then builds in about 0.89 ms instead of 1.17.
Large files build 4 to 6% faster. The other commands here use the ordinary release build.

```sh
cargo rustc --profile tiny --locked -p faun-tiny --bin tiny-core -- \
    -C target-feature=+crt-static -C relocation-model=static
target/tiny/tiny-core demand tiny/cases/fib.fn -o "$out/fib"
```

```sh
cargo build --locked --release -p faun-tiny --bin syntax-bench
set -- -C target-feature=+crt-static -C relocation-model=static -C strip=symbols
cargo rustc --release --locked -p faun --bin faun -- "$@"
cargo rustc --release --locked -p faun-tiny --bin tiny-core -- "$@"
python3 tiny/core.py target/release/faun target/release/tiny-core "$out/results" --runs 100
target/release/syntax-bench 10 4 tiny/cases/*.fn
```

`core.py` compares output across inputs, checks type errors and verifies
identical code from one file or many. It rotates compiler order and uses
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
File close does not wait for storage synchronization. The separate
`syntax-bench` harness measures the full Faun lexer and validated parser
over preloaded source, including destruction of tokens and trees. Its
worker count applies to independent files. It leaves the stock CLI's
scheduling unchanged.

## Demand-driven specialization

Both commands check the specializations reachable from the entry point.
The choice of command affects how much syntax the loader parses up front.

```sh
cargo build --release --locked -p faun -p faun-tiny --features faun-tiny/barb
out=$(mktemp -d)
TINY_TIME=1 target/release/tiny-core demand tiny/semantic/main.fn -o "$out/example"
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

A definition has a slot for its first specialization. A call with the
same arguments uses it directly. For an unannotated definition the
checker skips any trailing arguments matching that first instance.
If only `f` changes in `apply(f, x, y)`, one table lookup finds the
variant. The key includes the definition number, the callback and the
position where the matching suffix starts. Longer keys are built from
right to left using the same table. A declared signature can coerce
arguments while checking a callback, so these keys keep all arguments.
Two private callbacks with the same spelling keep distinct numbers.
Only unresolved argument types, including either member of a pair,
trigger the guard against an unbounded cycle of new specializations.
All loaded files have their imports and exports checked. Use explicit
sibling imports such as `import ops {apply}` or `import ops {apply: run}`.
Loading and checking use one thread.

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

[The loop builder](src/core/front/loops.rs) reads operations in source
order. A range travels as its exclusive bound. A mapped value becomes
the input to the next callback. Each filter opens a branch around the
rest of the pipeline. A failed test passes the old accumulator to the
next iteration.

For `retain(change(xs, f), p).sum()`, the reader remembers `retain`
while reading its first argument. The comma after `change(xs, f)`
introduces the filter callback just as a dot would in
`xs.map(f).keep_if(p).sum()`. The function and expression depth keep commas
inside callbacks separate. A fold uses its own loop in both spellings.

The builder reserves an output array before the loop. If the pipeline
ends in a sum, the builder shortens the preceding block to drop that
allocation. Two block parameters carry the index and running sum.
Otherwise the loop stores the accepted elements and tracks their count.
A pipeline can use named callbacks or lambdas that capture scalars.
Fusion assumes pure, terminating callbacks. It still relies on recognized
operations.

```sh
cargo build --release --locked -p faun -p faun-tiny
python3 tiny/fusion.py target/release/faun target/release/tiny-core "$out/results" --runs 21
```

Use `--runs 0` for correctness checks alone. The harness checks exit codes
against independent sums and rejects invalid programs, including calls
to the undeclared method `filter`.
It rotates the order of fresh processes on one
CPU, with fresh source files, cache directories and outputs. The OS page
cache stays warm. The three timed range programs each visit 8,000,240
elements. A separate generated program has 4,093 pipelines in 8,186
reachable functions. The harness times demand builds of that program
and checks the results.

## Finishing one specialization at a time

In [fixed.fn](stream/fixed.fn), the imported function `fixed` returns
three elements on either branch. Another import, `forward`, returns its
argument. The caller can use 3 as a loop bound even after the checker has
emitted both functions.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny --bin tiny-core
target/release/tiny-core demand tiny/stream/fixed.fn -o "$out/fixed"
```

The compiler registers a specialization before checking its body. This
gives recursive calls a function number. A single table indexed by
specialization holds the ownership transfer rule and result layout.
An ordinary scalar function needs no entry. A pair result records both
field types and a wider tuple records its array type and width. A list
result can record its length once the body checks. This can be a constant or
the length of a particular parameter. Callers substitute their own argument
for that parameter. If two branches disagree or a recursive call has no
summary yet, the caller reads the length at runtime. A known empty input
still evaluates its producer and skips the loop.

Ownership analysis and register allocation use the same walk over
loop inputs. After emission the next function can reuse the SSA buffers.
The emitter patches local branches immediately. Calls and references to
literal data wait until final assembly. While patching calls, the emitter
tracks the earliest required group of runtime routines. It copies from
there to the end of the runtime once. The output file is created only
after the whole check succeeds.

## Data types

```faun
Expr : [Num(Int), Add(Expr, Expr), Mul(Expr, Expr)]

simple : Expr -> Expr
simple(Add(Num(0), e) | Add(e, Num(0))) -> simple(e)
simple(Mul(Num(0), _)) -> Num(0)
simple(e) -> e
```

A program can declare several types like this one, and they can refer to each
other. A constructor takes up to 100 fields. A field can be a number, a
string, a list, a record or another data type. `==` compares values if the
fields are all integers and Booleans, or calls the type's own `equals`.

A type can have parameters, such as `Tree(a) : [Empty, Node(Tree(a), a,
Tree(a))]`. A program that uses `Tree(Nat)` and `Tree(Str)` gets a separate copy
of each function for each of them. The items of an empty tree can be unknown at
first, as in `xs.fold(Empty, |tree, x| tree.insert(x))`. The checker then finds
their type from a later `insert`, or from the signature of a function that takes
the tree.

A value is a pointer to a cell with the constructor's index and then the
fields. A constructor without fields is a constant in the executable. A type
whose fields are all scalars uses a record instead, so a loop can free it
[like any other record](#reclaiming-loop-allocations).

[Clauses and arms](src/core/front/cases.rs) run from top to bottom. When a
check fails, control goes to the next clause. Later clauses use the fields that
an earlier one has already read. The checker rejects a clause that can't match
and a match that misses a case. It leaves out the checks of the last clause,
because every other value has matched by then.

[data.py](data.py) compares programs that use these types with stock Faun.

### Collecting garbage

A program that has allocated enough since the last collection frees the
allocations that nothing can reach. [The collector](src/core/collect.s) treats
every word on the stack and in a register as a possible pointer. It then
follows the words in each allocation that it finds. It never moves an
allocation, so generated code doesn't have to describe its frames.

Cells of one size share chunks of 64 KiB. A table outside the chunks marks the
cells in use, so a cell has no header. Allocating takes the next cell from a
run of free ones. After a collection the allocator looks for runs in the old
chunks before it takes a new one. A chunk without any used cells can switch to
another size.

The heap can grow to 4 MiB plus twice what is in use before the next
collection. A list that a loop frees doesn't count. If a loop's accumulator can
contain cells, the loop leaves all of its garbage to the collector. A program
that never creates a cell never collects, because scanning its long lists would
make it slower.

Set `TINY_STRESS=1` when building `tiny-core` to collect at every small
allocation. A pointer that the collector can't find then fails in the first
test that uses it.

### Counting references

A file whose only data type has one empty constructor and one with one to three
integer or recursive fields counts references instead. If a program then uses
the type in another way, such as in a nested pattern, the compiler starts again
and uses cells.

[update.fn](adt/update.fn) copies one root-to-leaf path while retaining
the old tree. It sums both versions. [irregular.fn](adt/irregular.fn)
combines two different traversals of an uneven tree.

An empty value is zero. Nonempty values use 32-byte cells with their
own free list. Each cell stores a reference count and a child bitmap.
Once every type in a function is known, [a backward walk](src/core/builder/owned.rs)
over its SSA blocks counts references to the recursive values. In
`Node(1, t, t)` the walk adds a retain for the first `t` and the second
takes the reference. If only one arm of an `if` reads `t`, the other
releases it. A list callback that reads `t` retains it on each step, and the
loop's exit releases it. Opening a unique cell transfers its children.
Opening a shared one retains them.
The free list recycles cells until exit. The runtime traps on an invalid
count or a nonzero live cell count at exit.

With a release build of stock Faun, Python 3 and a C compiler for the
process timer, run from the repository root on Linux x86-64.

```sh
out=$(mktemp -d)
stock=target/release/faun
tiny=target/release/tiny-core
python3 tiny/adt.py "$stock" "$tiny" "$out/default" --runs 33
python3 tiny/adt.py "$stock" "$tiny" "$out/scale" --tiny-only --levels 13 --runs 27
```

Use `--runs 0` for correctness checks. The harness rotates order on a
single CPU, runs fresh compiler processes with new source paths, comments,
cache directories and outputs, and checks exit status and output streams.

## Checking signatures and scheduling work

A signature immediately before a definition can specify concrete inputs,
a result and pure callback types. See [typed.fn](stream/typed.fn). The
supported types include `Bool`, `Nat`, `Int`, `U8`, `U16`, `U32`, `U64`,
`F64`, `Str`, lists, records and the program's data types. This subset
does not implement generic constraints or effect signatures.

The checker assigns a function number and uses a concrete declared
result directly. Other results start with a fresh type variable. The
checker binds data arguments before checking callback signatures, so
a later argument can determine an earlier callback's input. Direct
checking normally queues new instances. Pattern clauses and library
definitions can demand a result immediately. A base clause can determine
the slots of a recursive pair return.
Checking identities across joins and arbitrary helper calls is incomplete.

A use that needs a concrete representation can suspend its caller and
check the callee immediately. Examples include calling a method on an
inferred list and passing a call result to a specialization.

To measure single-threaded throughput, run the following on Linux. The
harness uses a fresh process and output path for each build. It checks
the executable after stopping the timer. Each workload has two variants
with the same executable behavior. The second adds a checked signature
to each `p` function in the balanced call graph. Use `--callbacks` to
exercise 8,191 specializations of one function, each called twice.
The harness prints rates with and without counting the extra lines.
Use `--bindings` for a block with two bindings in every function or
`--lambdas` for a capturing callback at each leaf. Use
`--baseline /path/to/older/tiny-core` to compare demand across revisions.
Repeat the option to shuffle more compilers into each trial. Use
`--mixed` to insert one function containing a local
binding halfway through the file. Add `--unused 1`
for one unreachable function, or `--unused` for roughly half unused.
Use the same Rust flags for each revision when comparing static builds.

```sh
cargo rustc --release --locked -p faun-tiny --bin tiny-core -- \
    -C target-feature=+crt-static -C relocation-model=static -C codegen-units=1 \
    -C panic=abort -C strip=symbols
python3 tiny/throughput.py target/release/tiny-core /tmp/throughput.csv --runs 27
```
