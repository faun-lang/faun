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
4. As the checker reads a list pipeline it builds one SSA loop. Before
   inserting ownership operations it can also summarize a recursive
   function or rewrite calls using summaries of its callees.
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
parallel array. That byte distinguishes a word, a double, a pointer
and a pointer to doubles. A pending value keeps its type variable in
a separate list until the checker finishes the function. It resolves
these entries before saving a builder for fusion. A record still carries
a bitmap of pointer fields and the update pass tracks which calls can
return an alias of their input.

The [verifier](src/core/verify.rs) keeps the completed functions in
tests so it can compare register classes across calls and both result
slots. It also checks arithmetic, list reads and jumps. Run it on
another source tree with
`CASES=../benchmarks/programs cargo test --release --locked -p faun-tiny --bin tiny-core verify:: -- --nocapture`.
It checks programs that compile. Use `benchmarks.py --census` to
check coverage separately.

### Choosing which bodies to parse

In Primes, the syntax parser reads the signature of `strike` and the
callback in `main!`. The checker reads the two clauses of `strike`
directly into SSA when the program calls it. A complex parameter type
can need a syntax tree even when the function body doesn't.

The index walks back from arrows and guards to identify heads. It keeps
the deferred definitions together at the start of the file's definition
array. The syntax parser skips consecutive runs of those bodies, adding
the remaining definitions and lambdas after them. A zero in the table
of first specializations identifies an unused definition. After checking,
the parser visits any unused deferred bodies. Literal and directional
control checks cover the whole file. If the checker fails, the parser
checks all the syntax so the first syntax error takes priority.

Simple blocks can bind and shadow locals directly in SSA. The index
tracks the nesting depth at an argument lambda's opening bar. The next
comma or closing parenthesis at that depth ends the body. When a body
needs a syntax tree, the grammar reuses storage in batches of about
2,048 tokens. The index merges the two sets of spans in source order.
The checker finds a lambda by binary search. An ignored lambda sends
its enclosing body back through the grammar for syntax checks.

A lambda that captures locals passes their values as extra arguments.
The checker appends captured names and types to one array. The first
capture allocates a table of ranges indexed by definition number. When
another specialization captures different types or callback targets at
the same location, it gets another definition number pointing to the
same source. A single lambda supports up to 256 capture variants.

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

A definition number indexes its first specialization directly. The checker
keeps 16-byte instance records, a shared array of 12-byte arguments and
32-bit type variables. Additional specializations share a single table.
Global names borrow source slices and locals use a short reverse scan.

Each SSA instruction occupies 16 bytes, or 24 with its result number.
Calls and constructors index the function's operand array. Each run begins
with its length. Numeric literals for lists live together in a separate
array. Nested calls push their inputs onto one scratch stack. Up to four
logical argument types fit in a local array. Wider calls borrow a reusable
vector. Each 64-byte block holds a range in the function's instruction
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
exit with `h.exit!(U8.wrap(expression))` or a literal byte. Machine
arithmetic wraps at 64 bits. Full Faun can give different numeric results.

One recursive type may have an empty tag and a tag with one to three
integer or recursive fields. Direct checking supports two-clause matches
on the first parameter. Some recursive readers need callee summaries. General packages, effects, escaping lambdas and
general patterns still require the stock compiler.

### Library facts and user definitions

For `List.range(n).map(f).size()`, direct SSA reuses `n` after the
loop. Inserting a filter can change the result length, so the checker
then emits a load. In either case the program still evaluates `f`.

Cargo reruns [the build script](build.rs) when a file under `library`
changes. It parses each common, float, shared target and Linux x86-64
source once. The [catalogue](catalogue.rs) uses the prelude imports and
data declarations to find the type and constructor names for native
representations. It packs the library clauses, signatures, lambda spans
and facts into the compiler. A cold compile looks up entries in place.
It reads no library files and writes no cache.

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

Set `TINY_NO_RECOGNITION=1` to exercise ordinary lowering for the
nine user and library traversals tested below, plus library range,
repeat, count, all, append, times and select. The switch also disables
recursive summaries and fusion. It leaves required representation,
host and primitive operations enabled. Some methods still need a specific
implementation, including indexed access followed by `ok_or`, Boolean
arrays, flattening and sums over a generic zero. The ordinary path can
reject unsupported expressions even if a fast path exists.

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

A top-level list pattern with a second clause is a candidate for the
same traversal checks used to build the library. The checker compares
the base case, bindings, calls and argument order. It accepts an omitted
signature or the library's generic signature with the same type variable
names. The [traversal tests](recognition.py) compare nine renamed
definitions against the corresponding library calls. With recognition
enabled they produce identical images. With it disabled the suite checks
output against stock Faun, including capturing callbacks. It also checks
seven valid mutations and four invalid definitions.

The general clause path supports empty and head/rest lists, wildcards,
Boolean tags, zero and successor. It tracks coverage for up to six
argument positions. List patterns can project several arguments after
testing their lengths. Taking a tail or constructing a nonempty list
copies words. Repeatedly taking tails can therefore use quadratic time
and space. Use small inputs when testing without recognition.

[Tally](natural/main.fn) has a nullary constructor and a constructor
taking one Tally. The compiler checks its pure method signatures and
recurrences, then represents each value in one word. It can recognize
construction, conversion, addition, subtraction, multiplication and
repetition. Multiplication requires the expected addition method.
This works for one such local type. Arithmetic has the same word limit
as other numbers. The compiler can still reject ordinary calls outside
the subset when a definition fails recognition.

The index runs these checks automatically. Ordinary
scalar functions skip them. To compare machine code, stock outputs and
handling of changed definitions, run the following after building both
compilers.

```sh
python3 tiny/recognition.py ../faun/target/release/faun target/release/tiny-core
python3 tiny/natural.py ../faun/target/release/faun target/release/tiny-core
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
```

Here `../faun` is a separate checkout of main. The census prints the
first failure for each root, with a caret at the reported byte offset.
The output checks compare 20 unchanged programs with stock Faun on
small inputs. They also check the saved answer at each program's
check size. For stdin programs the harness calls the benchmark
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
with a fallback arm. A restricted `Result` with a natural number or
word list as payload and one possible error uses a single word. All
bits set represents the error. This relies on the payload fitting in
the remaining range.

### Arrays and fold state

A range travels as its exclusive bound. Other numeric lists use a length
and one machine word per element. The checker expands callbacks into the
loop body for `map`, `map2`, `keep_if`, `keep_while`, `fold`, `fold_right`,
`running_fold`, `flat_map`, `map_with_state`, `count`, `find_index`, `any`,
`all` and `times`. A fold over zipped lists stops at the shorter length.
Maps and filters can share a loop with each other and a final sum.
A `get`, `first` or `last` followed
by `ok_or` selects the fallback when the index is outside the list.

A local pair names two SSA values. The loop header takes both along with
the index, so a step can swap the two inputs. Calls pass pairs as two
arguments and return the components in `rax` and `r14`. Joins and
recursive tail calls preserve both values. One closed record alias can
have up to 14 scalar or numeric list fields. A spread copies any fields
that the literal leaves out. A list of records stores one pointer per
element.

Word-list updates start with a defensive copy. Each numeric list in
the initial fold state also gets its own copy, even for a read-only fold.
For a function taking and returning an array, the ownership check can
remove the copy when the input is unique and dead after the update.
The check tracks the first 128 SSA values and keeps the copy when it
cannot prove uniqueness.
Appending to a unique buffer doubles its capacity when it fills.

For an array or record accumulator the compiler saves the allocation
list before entering the loop. The next state keeps reachable records
and arrays alive. A bitmap identifies the list fields of each record.
The runtime marks their links before walking back to the checkpoint.
Records and arrays of up to 29 words use separate slabs.
The allocator recycles larger arrays of the same size. Each 4 KiB slab
has a free list and a link to the next slab with space. Other temporary
arrays can live until process exit.

`Nat`, `Int` and bytes share a machine representation. Byte wrapping is
explicit. Subtraction saturates at zero for known natural operands,
including range indices, list sizes and declared natural parameters.
Numeric inference remains incomplete. Lists of integers and naturals
share one type, so reading a natural back from a list can lose this
distinction. The prototype also lacks general closures and ownership
analysis.

For a pure unsigned recurrence whose step combines earlier values with
wrapping arithmetic, the emitter can keep a bounded window of results
in registers. Other functions use the ordinary call sequence.

The [register allocator](src/core/native/homes.rs) walks each function
backwards. At the last use it chooses a register from a mask of free
registers or assigns a stack slot. At the definition it frees the
register. A value used inside a loop but defined outside needs a
register that stays free for the whole loop. Calls pass the first five
words in general registers. The caller saves live general registers.
Doubles use SSE2 and live in XMM registers within a function. Those
that survive a Faun call get stack slots.

`List.repeat` with a Boolean value allocates a byte per element until
process exit. Reads support `size`, `get` compared with `Ok` and `count`
with an identity predicate. A backward check of live SSA values allows
`set` to update the same storage when the original list has no later use
on that path. The compiler rejects updates that need a copy. The check
tracks list bindings in the first 128 SSA slots of a function.
A tail call that advances the index by a fixed stride and sets a constant
Boolean until the index reaches the length can use a loop with a single
bounds check per store.

### Workers and measurement

Native builds use one thread. The `parse` benchmark can distribute whole
files among workers. `TINY_JOBS` ranges from 1 (default) to 64.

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
gives recursive calls a function number. Once a body checks, the compiler
saves the result length if it knows it. The length can be a constant or
the length of a particular parameter. Callers substitute their own argument
for that parameter. If two branches disagree or a recursive call has no
summary yet, the caller reads the length at runtime. A known empty input
still evaluates its producer and skips the loop.

After emission the next function can reuse the SSA buffers.
The emitter patches local branches immediately. Calls and references to
literal data wait until final assembly. The output file is created only
after the whole check succeeds.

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

[Tree summaries](src/core/front/tree.rs) inspect the completed SSA
of small functions while a caller waits for their result. The matcher
checks the branches, the arguments of recursive calls and the operations
on their results. It limits the search to 64 values and checks for unused
computations before replacing a traversal. A uniform tree and an additive
reader can become a loop over depths. A reader of a partly shared binary
tree can compare the child pointers and visit identical children once.

[Irregular folds](src/core/front/reduce.rs) can specialize a builder for a
reader at the entry point. The compiler keeps copies of eligible builders
with at most 24 values and 16 blocks. It replaces constructors with the
reader's combining operation and redirects recursive calls to the new
specialization. It assigns the new function numbers after draining the
ordinary work queue. A plan with more than 16 specializations is abandoned
before any of them are emitted. A partial traversal can still compute an
ignored child.

An unrecognized producer and reader use the ordinary heap path. Previously
emitted machine code can remain in the executable after fusion.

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
the reader sharing rewrite. Repeated constructor arguments can still
share a child. SSA ownership analysis remains active.

## Checking signatures and scheduling work

A signature immediately before a definition can specify concrete inputs,
a result and pure callback types. See [typed.fn](stream/typed.fn). The
supported types are `Bool`, `Nat`, `Int`, `U64`, `U8`, `F64`, lists of these scalar types, one closed
record alias and the local recursive type. `U64` uses unsigned comparisons. `Nat` and `Int` share
the same signed machine representation. This subset
does not implement generic constraints or effect signatures.

The checker reserves the result variable and function number before
checking callback signatures. Direct checking normally queues new
instances. Pattern clauses and library definitions can demand a result
immediately. A base clause can determine the slots of a recursive pair
return. Generic arguments bind type variables in declaration order.
Checking identities across joins and arbitrary helper calls is incomplete.

A use that needs a concrete representation can suspend its caller and
check the callee immediately. Examples include calling a method on an
inferred list and passing a call result to a specialization. To obtain
recursive summaries the checker also follows calls from wrappers up to
32 levels deep. Calls inside recursive matches normally stay queued.
Those readers can be emitted without looking for a summary when there
is no waiting caller.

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
