# Building SSA directly

The file [fib.fn](tests/programs/basics/fib.fn) computes Fibonacci of the process argument
count plus eight. Without extra arguments, the program exits with status 34.
Two arguments give 89. The argument count includes the executable name.

On Linux x86-64 run from the Faun root with Rust 1.99.1.

```sh
out=$(mktemp -d)
cargo build --release --locked -p faun-tiny-cli
target/release/tiny-core build tiny/tests/programs/basics/fib.fn -o "$out/fib"
"$out/fib" a b
echo $?
```

The compiler writes the executable directly.
If the output already exists, it writes a new file and renames it, so that an
older program can keep running.

[The README](README.md) describes the crates and how to add a target.

## Parsing on demand

`build` reads one main file and the files that it imports. A path such as
`geometry.shapes` names `geometry/shapes.fn` or `geometry/shapes/shapes.fn`
relative to the package root. If both exist the import is ambiguous. An
import with an empty list of names still checks the imported file.

The compiler checks
the syntax of all definitions. After the calls from `main!` it checks the
unused functions whose signatures give it arguments it can build. For
`count : List(a) -> Nat` it can supply the list itself, with `Nat` for `a`,
since inference checks that a body works for any type. The checker reuses its
SSA buffer for these calls and skips ownership and machine code.
If a function has no signature, it has the one that
[inference](#inferring-signatures) found, with `Nat` or `Int` for a number that
nothing decides. For a parameter that is a function, it passes one from
[placeholder.fn](library/placeholder.fn), whose result can have any type.
Only inference reads the rest: functions with an open record, a `where` clause
or a parameter whose methods don't decide its type. It doesn't notice a missing
case there.
An unused function with a supported signature can give an error if
its body uses a feature outside the native subset.

For `_ = walk(a, v)`, the checker still checks the call and its
arguments. When the expression names no effect and the call supplies
the discarded result, the builder drops the call. Even a call that
returns a tree can disappear this way.

1. The loader keeps one array of 12-byte tokens per file. The grammar
   reads leading imports and exports, leaving bodies for the index.
   Interleaved directives require a full module tree. The index records
   definitions, signatures and type layouts and links the imports.
   If a function has no signature, [inference](#inferring-signatures) writes
   one and the index adds it.
2. Starting at `main!`, each new combination of definition, argument types
   and callback targets gets a result type and a place in the work queue.
   Recursive calls can use the result before its type is known.
3. The checker reads the tokens of each reachable body and emits SSA.
   A failed guard can continue into the next clause, which binds its own
   names to the same arguments. Branches pass values to a join.
4. As the checker reads a list pipeline it builds one SSA loop. It
   inserts ownership operations once the body is complete.
5. The compiler passes each finished function to the
   [target](src/target.rs) and reuses the SSA storage. The x86-64 target
   writes its machine code into an ELF image. Once the outstanding type
   checks finish, the target patches the calls and returns the executable.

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
Each SSA value has a 16-bit type number in a parallel array. The
checker and emitter use the same numbers, so `Int` and `U64` stay apart.
A physical record carries a bitmap of the fields that own references.

In `f(0) == f(1)`, the checker can finish the caller before it knows
that `f` returns an `F64`. It keeps the pending value numbers and their
type variables together. If any remain unresolved at the end of the
caller, the checker saves its SSA and follows the first newly queued
callee. It retries the pending entries as callees finish and reuses a
spare SSA buffer. Other functions keep their queue order. Chains and
cycles can keep bodies until the queue empties.

The [builder](src/builder.rs) uses three modes to resolve a value's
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
For doubles, `compare_f64` in [text.ops](targets/runtime/text.ops) orders negative
zero below positive zero and treats all NaNs as one value above infinity.
Branches and comparisons that produce a Boolean use the same flags.
For a three-way comparison, one SSA instruction gives the tag of
`Lt`, `Eq` or `Gt`. Both targets read the flags twice after one comparison.

The [verifier](src/verify.rs) runs only in tests, where it can look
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
`CASES=../benchmarks/programs cargo test --release --locked -p faun-tiny verify:: -- --nocapture`.
It checks programs that compile. `bench.py programs` lists the others.

[fuzz.py](fuzz.py) generates random programs from the part of Faun that
tiny-core supports. It builds each one with both compilers, compares the
results on five inputs and shrinks any program that differs. Its numbers
include values around 2^61 and up to 10^25. About half of the programs are
ordinary functions over lists and texts, and the others nest expressions
deeply. About 1% of the programs use something that tiny-core rejects.

With `--data` it makes the programs of [fuzz_data.py](fuzz_data.py) instead.
These rebuild trees in helpers, map lists of records again and again, compute
sequences from earlier terms, call functions in cycles, and run loops over lists that
are long enough for vectors.

To see whether it finds a kind of bug, run it on a compiler that has one. If
a few hundred programs don't show the bug, add what they lack.

```sh
python3 tiny/fuzz.py target/release/faun target/release/tiny-core --seed 0 --count 1000 --save "$out/random"
CASES="$out/random" cargo test --release --locked -p faun-tiny verify::
```

### Choosing which bodies to parse

In Primes, the syntax parser reads the signature of `strike` because
it mentions `List(Bool)`. The checker reads both clauses directly into
SSA. The index can read signatures like `(Nat, Nat) -> Nat` on its own.

The index walks back from arrows and guards to identify heads. It counts
nested delimiters so a comma inside `{x, y}` or `[x, *xs]` does not start
another argument. A constructor like `Node(left, right)` tells the index
to send the clauses to the [matcher](src/front/cases.rs). It can leave
the field names and the body for the checker. The checker can unpack a record and check operator
precedence while building SSA. It uses the syntax crate's rule for when
two operators need parentheses. Constants, type declarations, early
returns, blocks with effects and signatures with type variables go
through the grammar. Other functions in the same file can defer their bodies.

The index keeps the deferred definitions together at the start of the
file's definition array. The syntax parser skips runs of those bodies, adding
the remaining definitions and lambdas after them. A zero in the table
of first specializations marks a body the parser still needs to visit.
A function checked from its signature alone keeps its entry, so the
grammar can skip its body too. The scan flags character,
string and decimal literals for validation. Non-ASCII source also needs
a check for directional controls, including in comments. If the checker
fails, the parser checks all the syntax so the first syntax error takes
priority.

Simple blocks can bind and shadow locals directly in SSA. The index
tracks the nesting depth at an argument lambda's opening bar. The next
comma or closing parenthesis at that depth ends the body. When a body
needs a syntax tree, the grammar reuses storage in batches of about
2,048 tokens. The index merges the two sets of spans in source order.
The checker finds a lambda by binary search. While collecting captures it
checks names and looks for effects. In a body with more patterns, a bare
name might introduce a binding. Only call heads are checked there.
An ignored lambda sends its enclosing body back through the grammar for
syntax checks. Its argument types can remain unknown.

In an inlined callback the frame holds its arrow. A step of `map` or `fold`
has a pure arrow. `each!`, `try_each!` and functions such as `close_after!` give
theirs an effect arrow. An inner `map` therefore can't call `host.println!` even inside
`each!`. The outer arrow is restored after the step.

An effect is a function that can have the type `Host` among its parameters. A
host takes no register, so calls don't pass anything for it. A result of `[]`
means that the effect ends the program, and code after the call never runs.
Code can call other effects wherever it can print. See
[effects.fn](tests/programs/functions/effects.fn). If the text to print calls
an effect, the program finishes the text before it writes any of it.

A lambda that captures locals passes their values as extra arguments.
Only lambdas passed as arguments get an entry in the closure table.
Each entry points into one array of captured names and types. The checker
binds those names as it creates the extra SSA parameters. If another
specialization captures different types or callback targets at the same
location, it gets another definition number pointing to the same source.
A single lambda supports up to 256 capture variants.

The compiler uses full syntax indexing when it cannot identify boundaries,
including some files with type declarations. There is
no expression IR between the checker and SSA. Storing the shape of each
expression didn't make builds faster than reading the tokens again. A failed
check ends the build after syntax diagnostics.

As an independent check, [the token mutation test](src/oracle.rs) compares the
on-demand parser with the full one, including edits to unused code. The
[test programs](tests/programs) have expected results that stock Faun wrote.

### What stays live

On x86-64 a definition occupies 16 bytes. Its token positions and signature
offset are 32 bits. The parameter count is limited to 65,535. Each file
stores its signatures as one array of 8-byte types. Parameters precede the
result. A callback refers to another run in the same array. Generic variables
have local numbers in order of first use.

The checker gives scalars, records and each level of lists the same
order of type tags. Adding one stride wraps an element in a list.
Subtracting it recovers the element. Text and ranges have separate tags.
While a use can still decide what a list holds, as with `[]` and `[1, 2]`,
its type is generic with one argument, like `Result`. It becomes a tag once
the items have a type.

The first call registers its argument types directly. Later calls use
the definition number to find that instance. The checker computes keys
as it compares arguments and shares one table for extra specializations.
An instance occupies 16 bytes, an argument 12 and a type variable 8.
Global names borrow source slices and locals use a short reverse scan.

Values, blocks and functions have separate 32-bit [index types](src/ssa.rs).
The entry block's parameters are the function's, and a jump passes a value
for each parameter of its target. A [builder](src/builder.rs) emits
the instructions and closes the blocks. It also holds the types that are
still undecided. Once the types settle, the [ownership walk](src/share.rs)
can finish the function and hand it to the back end.

Each SSA instruction occupies 16 bytes, or 24 with its result number.
Calls, constructors, jumps and returns refer to a run of the function's
operand array by its start and length. Calls to runtime routines have
their own instruction. Numeric literals for lists live together in a separate
array. Nested calls push their inputs onto one scratch stack. Up to four
logical argument types fit in a local array. Wider calls borrow a reusable
vector. Each 32-byte block holds a range in the function's instruction
array. Ownership analysis records where to insert retains and releases,
then appends the revised blocks and redirects their ranges. Each retain
or release holds its one operand directly. The walk adds no values or
operand runs. The next function reuses the buffers.

The emitter builds a record's pointer bitmap while storing its fields.
It passes the item size and, for updates, whether the items own references
as constants from the final list type. Even an append to an empty list has
a result type by then. The emitter keeps literal bytes together. Each unresolved
call stores its target in the displacement field, so only a four-byte
patch position needs to live outside the image.

### Supported programs

The checker reads scalar constants at their use sites. The program
evaluates reachable computed constants once at startup and saves each
result in a slot. An unconditional cycle of reads between constants is
an error. A branch or a function that computes a constant can mention
it again. The checker uses its result type immediately. Once it knows
the order of initialization it fills in the slot for that read. If the
read runs before the slot is ready, the program hangs. In
[`first`](tests/programs/constants/guarded.fn) only a failed lookup
would read the slot early.

A constant that only combines numbers, such as `depth = 256 / levels + 1`, needs
no slot to be read. Once its function is ready, each later function has the
number in its place, so `n * depth` multiplies by 17.

Numeric list literals can live in the executable. An update
copies a list from either source before the first write.

The direct path supports named functions and callbacks, pure signatures with
some type variables, local bindings, guards, conditional returns, decimal and
hexadecimal integers, Booleans, arithmetic, shifts, comparisons,
short-circuit `&` and `|`, parentheses, calls and `if … then … else …`. The entry can read `h.args!().size()` and
exit with `h.exit!(U8.wrap(expression))` or a literal byte. `Int` and `Nat`
have no size limit, as in full Faun.

A program can declare several [data types](#data-types), with or without type
parameters, and use the library's [`Map`, `Set` and `SortedMap`](#library-types).
A package can use others by a path, as in `package {uses: {clap: "../src/clap"}}`,
but not by a URL. Escaping lambdas, workers and `try_every_order!` still require
the stock compiler.

For a program that uses `Files`, inference also checks how each body uses
open files, including bodies that nothing calls. A function can lend a file
to another function, move it, return it or close it. Each returning path
must agree about which arguments it takes. A lambda can only borrow its
captures and the file that `close_after!` lends it. The checker follows
the contents of `Ok`, tuples, lists and record fields. Some patterns that
take a custom variant apart and some higher-order uses are unsupported.
It does not check socket or process lifetimes.

### Library facts and user definitions

For `List.range(n).map(f).size()`, direct SSA reuses `n` after the
loop. Inserting a filter can change the result length, so the checker
then emits a load. In either case the program still evaluates `f`.

Cargo reruns [the build script](build/main.rs) when a file under `library`
changes. It parses each common, float, shared target and Linux x86-64
source once. The [catalogue](build/catalogue.rs) uses the prelude imports and
data declarations to find the type and constructor names for native
representations. It packs the library clauses, signatures, lambda spans
and facts into the compiler. Each entry gives the slot for its index.
The first ordinary call fills the slot and appends a reference to the
file list used for program sources. Slots are allocated in groups of 64,
so a single call needs only one group. The compiler reads no library
files and writes no cache.

A program that names `Map` indexes the definitions in its module that the
program [can reach](#library-types). The build script has already checked them,
so it adds a second list of tokens in which one name stands for each function's
body. The index then reads the signatures, patterns and type declarations. The
checker reads the body of a function when something calls it.

For a supported pure method, the checker can call the Faun definition
directly. It lexes just the requested clauses and uses their precomputed
index. It checks private helpers and callbacks as needed. These functions
use the same SSA builder as user functions. The compiler finishes the
callee first when its result determines the representation at the call
site. There is no separate evaluator for arithmetic methods.

The [recognizers](build/intrinsics.rs) check the bodies of operations with
a native implementation. For example, `List.range` calls a helper.
The checker uses the length alone to represent the result only when
the helper starts at the given value and advances by one. The caller
must pass zero as the starting value. Renaming either function leaves
the optimization available. Changing the step to two disables it.

The rules only read the library. A program that defines `map` or `fold` itself
gets the code for its own definition.

Other operations still need a specific implementation, including indexed
access followed by `ok_or`, sorting by integer keys, flattening and sums
over a generic zero.

Some floating-point and host operations
still depend on specific lower-level helpers. The compiler assumes the
current module layout, constructor order, host record fields and language
operator conventions. It does not verify the entire dependency graph or
support arbitrary user packages as a replacement for the prelude.

Both `Nat.distance` and `Nat.gcd` use their ordinary Faun definitions. The
build does not type check or compile the entire library, so the checker may
not support every definition in it.

The [matcher](src/front/cases.rs) tests a list's length before reading its
items. For example, [first_literal.fn](tests/programs/patterns/first_literal.fn)
matches `[0, *]` even when no earlier clause rules out the empty list.

To check patterns at [both ends](tests/programs/lists/both_ends.fn),
the matcher lines up item tests that can refer to the same position.
In `[True, *]` and `[*, False]`, the two tests refer to the same item on
a list of length one. They refer to different items on every longer list.
In general, once the longest prefix and longest suffix fit side by side,
the items between them have no effect on which clause matches.

The matcher records a row for each clause as it builds SSA. Suppose a tree
has two constructors, `Empty` and `Node`. The patterns `Empty` and
`Node(x, left, right)` each cover a whole constructor. When every clause
does this in the same argument and leaves the others open, the matcher
checks for a repeated tag and counts the distinct tags. The declaration
gives the number of constructors. A pattern for a whole constructor
stores no fields, even when it binds names. A guard without an `else`
can fail, so that row doesn't count towards coverage.

A pattern can bind a field that only the body reads. For example, in
`find(Node(a, m), n) if n < m then find(a, n)`, only `m` is needed to
decide the guard. The builder reads `a` on the successful branch, so
the failed branch can keep the original node intact.

For nested patterns like `Node(0, left, right)`, the matcher replaces a
column with its fields through the last one that any row tests. In this
example the matcher only needs the first field. A row of wildcards covers
every remaining possibility. When the arms join, the next match can
reuse the storage for the rows, the jumps and the types of their
arguments.

In `total([x, *rest], n) -> total(rest, n + x)` the tail only goes back to
`total` in the same argument. The [builder](src/builder/walk.rs) then moves the
body to a second function that also takes the position where the list starts.
It reads `x` at that position and passes the position plus one with the same
list. `total` calls this function with zero, so its callers don't change. The
builder does this on the finished SSA, so the syntax of the pattern makes no
difference. `xs.drop(k)` works like a tail too. The recursive call doesn't have
to come last, and several lists can have a position each. If every call moves two
lists along by the same number of items, as in `same([x, *xs], [y, *ys])`, they
share one. The list ends where its position is its length, so the test for `[]`
compares those two. The body can also read the length or the items of the tail. If it needs the tail or the whole
list in another way, as in `rest.append(x)`, it drops the items before the
position. A walk doesn't change its list in place. A list that a loop inside
the function needs whole doesn't get a position, and neither does a pattern
such as `[a, *middle, b]`.

A traversal such as `xs.drop(k).map(f)` or `xs.slice(i, n).sum()` reads `xs` from
where the part starts. Both inputs to `zip` and `map2` can start partway
through a list. Even if a part has a name, the compiler can remove the
copy when the last use is gone. Sorting and `keep_while` still use a copy.

Comparing part of a list, as in `xs.keep(n) == word`, or joining it to another list also
reads it in place.
If both sides are parts, the compiler copies only one.

[literals.rs](src/inline/literals.rs) compares a text with a constant of up to eight
bytes, as in `word == "if"`, without a call. It tests the length and reads all the bytes
at once. The read ends at the last byte, so it can start before the text, and a shift
takes those bytes out.

For `(front, rest) = xs.split_at(n)`, both halves use the same boundary,
the smaller of `n` and the length of `xs`. The [builder](src/builder.rs)
and [inliner](src/inline.rs) can then recognize `rest.concat(front)` as
a rotation of `xs`. If the program reverses or rotates `front` and joins
it to `rest`, the same operation can act on the first part of `xs`.
A private list keeps its buffer. A traversal such as `xs.reverse().map(f)`
can just read the items backwards.

An interpolated string adds each part to the text so far. A number after the first part
goes there without a text of its own. A piece of up to 16 bytes, or a number of up to
eight digits, is written as one or two whole words when there is room.
`xs.join(separator)` passes the separator to the routine that flattens a list, which
counts the items first and then copies every piece once.

Two tests in [catalogue.rs](build/catalogue.rs) change the library before
reading it. One renames its functions and types and expects the same operations
to be recognized. The other changes a body and expects its operation to be lost.

### Unchanged benchmark programs

With a checkout of [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks)
beside this repository, run the following from the Faun root.

```sh
cargo build --release --locked -p faun -p faun-tiny-cli
python3 tiny/bench.py programs target/release/tiny-core ../benchmarks --baseline target/release/faun
```

The script prints the first error of each program that doesn't compile. It
compares the output of the others with stock Faun on small inputs, and with
the saved output at each program's check size. For stdin programs it calls the
benchmark repository's input generator. Use `--only` to select programs and
`--full` to time the full size. Some programs can use much more memory at full
size.

An entry can read a decimal argument with
`get`, `try_map(Nat.from_utf8)`, `ok_or` and print integer or fixed-point
interpolations. Fixed precision takes a literal from 0 through 255.
`host.run!` appends a newline. Direct host calls can print text and
write a list of bytes to standard output or standard error.

[Decoding bytes](tests/programs/text/decode_utf8.fn) uses the same UTF-8
check as reading a line. The compiler recognizes the library clauses for
`Str.is_utf8` and `Str.from_utf8`, including the bounds on continuation
bytes. A successful conversion keeps the bytes it checked. The other
branch gives `Error(NotUtf8)`. Likewise, `Str.is_ascii` and
`Str.from_ascii` share a check for the first byte above 127. When
`ok_or` follows either conversion, the check chooses between the input
and the fallback. The compiler need not build a result or count a
reference to the chosen text just to pass it on.

The other fields of `Host`, such as `host.files` and `host.listeners`, have
their code in the library for [Linux](../library/targets/x86_64-linux),
[macOS](../library/targets/aarch64-macos) and [WASI](../library/targets/wasm32-wasi). The build script packs each target's
library like the [library types](#library-types), and stores what they share once.
The loader adds the modules of each field that a program names. `stdin`, `stdout` and
`stderr` rarely need theirs, so the compiler adds those only after an error and then
tries again. A target refuses a
program that needs a module it lacks. On macOS those are directories, windows, sound
and other programs. WASI also lacks tasks and sockets.

[system.fn](library/host/system.fn), with [linux.fn](library/host/linux.fn) or
[macos.fn](library/host/macos.fn), replaces the library's own module of system
calls. The build script fills in the numbers of the calls from
[numbers.txt](library/host/numbers.txt). The code uses routines that only library
modules can call. `system_call!` takes the number of a system call and up to six
words or lists of bytes. `system_read!` lets a call write to the end of a list. The
routines are in [calls.ops](targets/runtime/calls.ops). [wasi.fn](library/host/wasi.fn)
has all of this module for WASI.

Each task of `both!`, `first!` or `within!` has a stack of its own.
[tasks.ops](targets/runtime/tasks.ops) switches between them where a task waits.
A function that reads its frame or enters another stack can't be inlined, and
`Ssa::framed` marks it. [These programs](tests/programs/system) use files,
clocks, tasks, sockets and other programs.

`host.run!` and `host.try_run!` can take any function of the arguments, and
`host.run_stdin!` and `host.try_run_stdin!` any function of the input. The record
that the last two pass has no `args`. `try_run!` and `try_run_stdin!` write an
error to standard error and exit with status 1. The checker takes a parameter of type
`{x: Nat, *}` as a type variable. Each call decides all its fields, and the
types in the signature aren't checked.

Shortest Path reads a list of bytes with `host.run_stdin!`. Run Length,
Edit Distance and Sudoku use `host.stdin.map_lines!`. Both paths use a
64 KiB buffer. The line reader strips LF or CRLF, validates UTF-8 and
accepts a final unterminated line. Each line's temporary allocations
can be reclaimed after writing the result. Output errors terminate the
process.

A print adds each part of its text to a 64 KiB output buffer, and writes the
buffer when the call ends. `print_lines!` and `map_lines!` write many lines
together. The buffer is also written before each read, so `map_lines!` answers
a person or another program line by line.

`host.stdin.read_lines!`, `read_text!`, `read!` and `fold_lines!` return a
`Result`, so a program can handle a failed read.

A string uses the same storage as its UTF-8 byte list. Converting it to
bytes preserves any aliases. Splitting a string produces a list of strings.
The checker can bind a fixed number of elements in an `is` expression
with a fallback arm. A `Result` can
carry a natural number, a word list or a record in one register. An error
is a negative number in that register. In SSA the error has type `FAILED`,
which fits any result even before the checker knows the payload type.

Every error without fields has a number of its own. The
[front end](src/front/boxed.rs) numbers the names of the library down from -2,
and then the names in the program's signatures. A pattern compares the number,
so it can tell the errors of a function without a signature apart too.

An error from reading standard input is -1 and has no name. The checker rejects
a program that reads the input and handles its errors if it also names one of
them, or compares two results whose errors aren't known.

An error that carries a value makes the result a pair of two results, one for
the value and one for the error. The half that is absent is -1. The error can
be any value, such as `Str` or a data type.

A type that the program already gives decides what is written there. An `Ok(…)`,
`Error(…)` or list starts from the type of the parameter, the other items of its
list or the list before it, and passes that type on to the values inside. So
`f(Ok(200))` can pass a `U8`, and `[Ok(3), Error("no")]` stores both items alike.
See [expected_types.fn](tests/programs/results/expected_types.fn).

For `Problem = [Late(Nat), Early]`, the index checks how the package uses
`Problem` and `Late`. With only `Result(Nat, Problem)` and
`then Error(Late(n))`, the program can store a number for `Late`. A pattern
like `Error(Late(n))` needs the field. In each file all error sets that keep
their fields share a type, so an error can go from one set to a larger one
without a copy. A set that no `Result` names gets its own type.

A match has to cover the errors that the checker knows a value can have, or
else every error of that type. The type of a field in one doesn't narrow what
it can be. When `?` meets an error that is a number, it makes the value for it.

When `f(Error(e))` leaves out the type of the value, the call can skip the
clauses for `Ok` if the parameter is generic. A concrete signature keeps its
declared type for the value.

When two results share a layout with other results, equality compares only
the tags that either operand can have. A caller can add an error whose
fields have no equality method. That leaves the comparison in the callee
unchanged. See [closed_errors.fn](tests/programs/results/closed_errors.fn).

The checker rejects ordering and hashing if a signature lists several errors together.
The checker can still accept an error with a field of the wrong type.

The checker tracks which errors each result can have. They come from
signatures, library functions and the errors that a function makes, and follow
the result through `?`, joins, tuples and lists. The clauses of a match must
cover each of them. If they aren't known, the match needs a clause for any
error, such as `Error(_)`. A result with an error that a signature leaves out
can't be returned from the function, passed to it or go through its `?`.

`Ok(value)` and `Error(error)` start from the type that the function returns only if
the function can return them. If the program binds, matches or compares one, or calls
a method of it, it gets its own type. In `r = Ok(xs.sum() - 9)`, the number is a
`Nat` even in a function that returns a `Result(Int, Str)`.

### Arrays and fold state

A range travels as its exclusive bound. A parameter or result that promises
a list can require materializing the elements. Other numeric lists use a length
and one [item](#item-sizes) per element. The checker builds
loops for `map`, `map2`, `keep_if`, `keep_while`, `fold`, `fold_right`,
`running_fold`, `flat_map`, `map_with_state`, `count`, `find_index`, `any`,
`all`, `try_fold` and `times`. A fold over zipped lists stops at the shorter
length. A search such as `all` jumps to the end when it finds its answer.
The [code for that](targets/flow.rs) comes after the function, so the loop itself
only has the jump back. Until then its result stays what it is for a list without a
match. A fallible fold stops
on the first error. A lambda in a traversal
can use loop parameters directly. A named helper gets its own body.
Maps and filters can share a loop with each other and a final sum.
If a `flat_map` returns a fresh map of constant length, each inner loop
fills its own slice of one array. The row allocation becomes the offset
of that slice. On both little-endian targets a row that simply writes
the eight bytes of a word from low to high takes one store. Likewise,
a number made of four or eight neighbouring bytes of a list, lowest first,
takes one read. That speeds up hashing text.

Other rows are often new lists of a few items, maybe from either arm of a branch or
from a helper, as in `slots.flat_map(filled)`. [flat.rs](src/inline/flat.rs) puts
those items straight into the result, after inlining. The loop counts the words so
far, and the result starts with room for the longest row at every step.

Any other row is added to the result in its own step. If the code makes the row there,
as in `xs.flat_map(|x| ys.keep_if(f))`, [joined.rs](src/inline/joined.rs) first makes
room for it at the end of the result, and then its items go there. This also works for
`built.concat(xs.map(f))` in a fold. If the row comes from a `flat_map` itself, that one
adds to the list of the outer one.

A parser skips spaces, looks at the next bytes, and then drops those too. Each step
would make another list, and a copy if something still needs the text. So
[slices.rs](src/inline/slices.rs) passes a list that the program only reads and cuts
as the list it's from, where it starts there and how long it is. Dropping items then
adds to the start. This also works for parameters, results and fields, as in
`{rest: text.drop(n), line}`. If something needs one of them as a list, such as
`rest.append(x)`, it stays a list, and so does everything that it can come from. The
start of a list, as in `text.keep(n)`, also stays one if a function returns it, because a
list with one owner is cut in place. A
function can still return a part if one of its callers only reads it. The callers that
keep it then make the list themselves.

In `line.split(" ") is [name, count, _]`, each item is such a part of `line`. If the
program only measures and reads the list of items, the split gives a list with the
place where each one starts, and where another would start after the last. An item that
something keeps is copied where the program reads it.

After inlining, if a split on one byte only needs the first eight places, the
caller keeps those offsets and the length in its frame. The split still counts
every separator. An unknown index or a use that could keep the offsets needs
the ordinary list.

An error often keeps a word of its input, as in
`Nat.from_str(word).set_error(BadNumber(word))`. Most runs make no error, so the word
stays a part and the error gets a [copy](src/inline/slices/late.rs). But if a loop
or a recursive function could then copy the same part at every step, one copy is made
first. Something that succeeds and keeps the word also needs the copy first, because
that would only move it.

A `get`, `first` or `last` followed
by `ok_or` selects the fallback when the index is outside the list.

A fold whose state is a [tuple](#tuples-and-results-as-one-value) takes one
loop parameter per member, so a step can swap two inputs. A tuple in the tuple
has parameters for its own members. A branch that makes a tuple in each arm
joins them member by member.

The index assigns up to 2,048 record layouts across the package. Each has
up to 32 word-sized fields. Aliases can share a layout. A nominal
wrapper gets its own layout and method scope. The record in it has a layout
without methods, and `Log(record)` and the pattern `Log(record)` copy the
fields from one to the other. A record literal evaluates
its fields in source order and stores them in declaration order. A spread
reads only the missing fields. An ambiguous layout can fail compilation.
For `{ticks: .add(1), *m}`, the checker looks ahead for the `*` and reads
`m` once. It groups paths by their first field, so `a.b` and `a.c` build
one new `a`. Updating both `a` and `a.b` is an error in either order.

An open parameter such as `{x: Nat, *}` leaves the other fields to
the caller. The signature keeps the type of each required field. Once
the caller supplies a layout, the checker finds each field by name and
checks its type, even if the function never reads it.

A [record builder](src/front/builders.rs), `f.{a: x, b: y, c: z}`, calls `f`
twice. The first call pairs `x` and `y`, and the second makes the record from
that pair and `z`. The index lists the record as a lambda with two parameters,
and the lambda that makes a pair is in the built-in file.

If no type declares the fields of a literal, the front end sorts the names
after evaluating the fields. The first `{width: n, label: text}` makes a
generic constructor with fields `label` and `width`. Later literals with
the same names use that constructor, even if they come from the library
or have different field types.

The [builder](src/builder.rs) gives a record a value number and keeps
its fields together in declaration order in the SSA operand array.
For `q = {left: x, *p}`, reading `q.left` gives the value number of `x`.
The builder also remembers where it would allocate `q`.

As the builder writes a call, jump, return, store or tag-dependent field
load, it marks the records that need an address. Storing `q` in a list
needs one. Storing it in another record only needs one when that outer
record first needs an address. The builder follows nested fields once
at that point. If no address is needed, the function is ready. Otherwise
a single backward walk inserts the marked `Record` instructions at their
original positions, so a loop can share a record built outside it.

The builder passes a record as one value to a function or a block. A
return works the same way. Once the compiler can see how the function
uses the record, it can [pass just the fields](#passing-the-fields-of-a-record).
That decision applies to a record with or without a signature.

A lambda in `fold`, `fold_right` or `times` can carry the same fields
around the loop, one parameter for each. This works for a
local constructor. It also works for an incoming pointer when the first
lambda parameter unpacks the state, as in `.fold(totals, |{count, sum}, x| ...)`.
Otherwise an existing pointer stays intact, since splitting it can force
another allocation on every step.

A list stores the fields of small records [side by side](#item-sizes), and one pointer
for each larger one. Numeric, Boolean and
record lists nest up to four levels. Each level has the same sequence
of type tags, so adding or removing one level takes a fixed offset.
Boolean lists use one byte per element and share the ordinary list operations.
The checker stores a list's known length and any constraint on its leaf
type together, keyed by SSA value. A record needs per-field constraints
only while its types are open.

Sorting by integers uses stable bytewise passes over indices. If a key is
outside `-2^61..2^61`, it merges sorted runs of indices instead. Merging works
for every key but takes much longer when they are all words. Each
pass has a table to set up, so up to 40 words are sorted by insertion. A list whose
keys are in order already is its own result, and one in the opposite order gets reversed.

### Who can update a list

An update takes one reference to its list. If that is the only reference,
the runtime can change the list in place. Otherwise it copies the list,
takes a reference to each item of the copy and drops its reference to the
original. Growing at either end can need more room. Moving a private
buffer transfers all its items together.

The program tests this itself when it appends or replaces an item, and then writes
the item without a call. If the list is shared or full, [code after the
function](targets/update.rs) calls the runtime. An append to an empty literal
can go straight to allocating the buffer. When an update replaces a pointer,
the program drops the old reference just as it would for a local value.
A slot that the program already emptied needs no count.

A loop that fills a new list can do without one too. In
`to.map2(from, |old, x| old + x)` it reads `to` only at the index it fills next. If
nothing needs `to` after that, [overwrite.rs](src/overwrite.rs) passes it to the routine
that makes the new list. That returns `to` if it has the right length and no other owner.
It works for the second list as well, and for `List.range(n).map(|i| to.get(i)...)`. The
items have to be numbers that need no counts. A stencil that goes from one grid to
another and back then takes two lists instead of three. On large grids it runs almost
twice as fast, since the third doesn't fit in the cache.

A loop can start with a fresh list and update it in every iteration.
If every path to the next iteration hands over its only reference,
the [ownership walk](src/share.rs) replaces the check with a move.
Keeping a copy of the initial list or saving an intermediate result
can make the check necessary again.

Two bindings can name the same SSA value. Only uses that take the value
count. In [temporary_alias.fn](tests/programs/ownership/temporary_alias.fn)
a loop sometimes gives one list to two parameters. Each parameter owns a
reference. After the loop reads the second list, its reference goes away
and the first list can grow in place again.

The [backward walk](src/share.rs) works on one function at a time.
Returns, jumps, constructors and most calls take their arguments. The last
such use takes the existing reference. Each earlier one needs a `Hold`.
A length or a comparison only reads its inputs. A last read needs a
`Drop` afterwards. A branch releases a value in the arm that doesn't
use it. A loop owns its state and keeps its captures across the back
edge. A literal carries a bit in its SSA type that exempts it from counts,
even in the pointer bitmap of a record. The walk skips functions without
any counted values.

A function that only reads its arguments can borrow them from the caller.
It can project fields and list items, call other known readers and call
itself. It must neither create nor return an owned reference. The caller
keeps the arguments alive through the call. The reader needs no counting
instructions, even at joins and in loops. Once a caller passes ownership
to an unfinished function, later callers must do the same. Checking a
callee before emitting the caller lets the caller borrow in turn, even
when the callee has no return annotation. The entry point has no borrowed
parameters, so it can first constrain the types of inferred results.

Outside readers, a function only borrows what it reads after its last
allocation. It takes the other arguments, so it can free a list before it
makes the next one. A function that calls itself still borrows them, because
it would count references on every call.

In `grow(xs, ys) -> ys.append(xs.size())`, a function can borrow
`xs` if the two lists have different item types. A mask says which
arguments to keep live. The callee marks each of these with the same
SSA bit as a literal. If both lists could be the same, `grow(a, a)`
must release its first reference before appending to avoid a copy.
A borrowed argument stays in its slot in a self call. A tail call
to an unfinished function could recurse through this one, so the
function takes all its arguments in that case.

Other functions can borrow what they read out of a record or list too. In

```faun
weight(rows, i) -> (
  r = rows.get(i).ok_or(blank)
  if r.seen then r.cells.size() else r.tag
)
```

nothing takes `r`, so it needs no count as long as `rows` stays alive.
[Loan analysis](src/loans.rs) looks backwards to see which reads can borrow.
Going forwards, it finds their owners, including at joins. On the same walk
it records which arguments the function can borrow, starting the set of
late reads again at each allocation. The reference counting walk then
treats each use of `r` as a use of `rows`, its owner. For a field, the
use only keeps that field of the owner, so the others can still move out.

A function that calls itself with what it reads can borrow that too. In

```faun
value(term, rules) -> match term
  Number(n) -> n
  Plus(a, b) -> value(a, rules) + value(b, rules)
  Rule(i) -> value(rules.get(i).ok_or(Number(0)), rules)
```

`term` can come from `rules`, which the function still needs after the call. So
nothing has to count the terms on the way. The analysis guesses that the calls
can borrow their arguments and tries again with fewer if one turns out to be taken.
Without `rules`, the function would take `term` instead. A program often walks a
tree only once, and then it's faster to free each node on the way than to
walk the tree again.

Keeping the owner longer can cost more than a count. The value gets its own
reference if something updates the owner before the last use of the value. It also
does if something takes a list out of the value, because that list could then no
longer grow in place. That doesn't matter if the program reads the same field of
the owner again later, because then the list is shared anyway.

For the remaining values, the walk can borrow a field or list item up to
its last read in the same block. When the next counting operation would
release that item, the walk cancels the release if the parent stays live.
Otherwise it releases the parent there instead. A transfer of ownership
between the projection and the release prevents this change.

In `xs.slice(i, n)`, a later use of `xs` keeps it alive. If the items
have no references, `CopySlice` borrows `xs` while it copies the part.
On the last use of `xs`, `Sublist` can shorten a private list in place
when `i` is zero.

A record can die one field at a time. For example, a cache update can
take `run.cache` while the caller still needs `run.hits`. The walk keeps
a mask of the fields that later instructions read. Passing the whole
record sets every bit. If only other fields remain live, `TakeField`
moves the field out of a private record. With the record in a register,
the program clears the field's bit so the release can skip it. Otherwise
it clears the slot. If the record has other owners, the read takes another
reference instead. When the program reads the last fields it needs,
`ReleaseRest` takes them all and releases the record. This is how `Node(a, n, b)` in a `match`
gives its children away.

Often the function then makes another record of the same type, as in
`Node(insert(a, n), m, b)`. [renew.rs](src/renew.rs) looks for one on every path
from the release. `Renew` takes the place of the release. It checks that nothing
else refers to the old record, that the size is right and that no other fields
need a release. The new record then gets the same memory, and fields such as `m`
and `b` stay where they are. If the old record is shared, the program lowers its
count and copies those fields to new memory. `Refill` writes the other fields.

In `balance(insert(a, n), m, b)`, the caller can also give the memory
of the old node to `balance`. A helper that takes apart a node and always
makes one of the same size can take this memory as a final parameter.
When the old node holds `m` and `b`, saving its address over the call to
`insert` is enough. The caller reads them again afterwards. A caller
with no node to give passes fresh memory.

`Node(make(n - 1), make(n - 1))` would put each node after everything under it, but most
programs then read the node first. So before a call that gives a
record, a function takes the `Space` for a record of the same type if every path makes one.
`Refill` writes the fields when they're there. Scene takes half as long with its nodes in this order.

`TakeItem` does the same for a list read when the next use replaces
that slot. Both moves end borrows. A borrowed parent can have a count of one even when its
owner still needs every child.

If one arm of a test replaces an item and the other returns the old list, neither can take the
item before the test. In the arm that replaces it, `Vacate` clears the item's place and drops
its reference when the list has one owner. The item is then private again if nothing else
holds it.

`tasks.update(i, |task| {runs: task.runs + 1, *task})` writes only `runs`. The other words
are already there, so the compiler leaves out their writes and counts.

In `rows.get(i) is Ok(row) else return rows`, the bounds check can
branch straight to the failure path. The successful path reads the
item directly, so a subsequent `rows.set(i, ...)` can take the row
without first joining it with an error.

A pattern reads all its fields before the code tests anything. In

```faun
find(Node(a, m, _), n) -> if n < m then find(a, n) else Leaf
```

only one arm needs `a`. Its record keeps `a` until the branch, and the
arm that needs it takes it there. The other arm releases the record without
counting `a` at all. If both arms need fields and neither needs the record,
taking all the fields before the branch costs less. If the record borrows from
an owner that the arm keeps, only that arm counts `a`.

### Copying functions into their callers

The compiler keeps the checked SSA of every function until it has all of them.
It then goes through the calls from `main!` and from each constant, and
[finishes a function](src/inline.rs) after the functions it calls. A small one
gets copied to each place that calls it. For example, given
`score({a: n, b: 2, c: 3, d: 4})`, the caller already has the four fields.
The cost of copying `score` depends on what it computes with them.

Each block and most instructions cost one. The estimate skips small number
literals, record construction, field reads and extra results of a call.
A call can spill registers and a write can need a private copy, so each
costs four, as much as a branch with two arms and a join. Reading a packed
item costs one and writing it costs four, however many words it takes.
A call to the function itself can become a jump and costs one.

If a helper returns a record that it just made, its caller can often read
the fields directly. A caller that tests a result can do the same with
the record in `Ok`. In `word(input)?`, only success needs the new input.
The estimate can leave out empty blocks that just pass values along.
A recursive function still pays for every block.

A function costing up to 14 is small and goes into every caller. A larger one
goes where the copy removes enough to pay for the code it adds.

- With one call, the original goes away, so the function can cost up to 100.
- If that call repeats and the function makes at most one call itself, it can have
  any size. The loop over digits in Sudoku takes in the check of a row, a column
  and a box this way.
- If that call repeats and the function makes more calls, it can cost up to
  220. It saves registers around those calls each time it runs, and a copy leaves
  that to the caller. The loop in Richards takes in `run` this way, with the code
  for all four kinds of task.
- If every call repeats, all the copies together can cost up to 200.
- If more than half of the calls pass a constant text, as in `token(input, "+")`,
  all the copies together can cost up to 400. Each copy knows the length and
  the bytes of its text, so it can compare them without a call.
- A function without branches can cost up to 100 in each place if any call
  can repeat or it updates a list. Copying consecutive updates together lets
  them share the first check for a private list.

A function that loops call often has helpers of its own. In Camera Pipe, a loop
calls `sharpened`, which calls `blurred` three times. If only loops reach a helper,
its calls count as repeated too, and in the caller the loop can compute what
they share once.

In `walk(n - 1, mix(x, n))`, `mix` can
repeat each time `walk` calls
itself. The compiler finds these calls as it walks the blocks backwards
to find calls inside loops.

Instructions that cost nothing still take space, so a body of more than 440
instructions stays where it is. Counted loops stay separate so they have the
registers that the caller's values would take.

When each block jumps to the next, the copy can use the arguments of a
jump directly in the next block. A parameter remains only when its type
requires it. A later read can then see the record that supplied a field.

The [inliner](src/inline/unroll.rs) writes out every step of a short loop
that counts from zero to a constant, as in `List.range(7).fold(...)` or
`8.times(...)`. The index is then a constant in each copy, so a test like
`k < 3` has only one arm left. The steps can branch, but can't hold
another loop. All the copies together must fit in 100 instructions. The
loop must also be inside another loop or in a function whose calls repeat,
because one that runs once saves too little to pay for the copies.
Arithmetic on only the index and constants doesn't count, because each copy
has its result.

A loop that can stop early, like `List.range(9).all(|i| f(i))`, sets its index to
the limit to do so. In the copies that step jumps straight past the last one,
so nothing tests the index. These copies can take up to 300 instructions.

If the loop reads a short constant list, each copy also has its item as a
constant. For example, in `offsets.count(|(x, y)| test(x, y))`, both
arguments of each call become constants. These copies can take up to 200
instructions and the loop can run just once.

A short new list that only the loop reads works too, as in
`[x - 1, x + 1].fold(found, enter)`. Each copy uses the values that the list would
have held, and nothing makes the list.

With one call from outside and at most 14 instructions, a recursive
function also qualifies. Copying the first step of a search lets it find
its answer on the first try without a call. Later steps still need the
function's own body. If the compiler changes that body to
[pass fields](#passing-the-fields-of-a-record), all callers use the new
signature. Copying the original body would leave a recursive call that
still passes or expects a whole record.

When a search calls itself with only the index changed, the caller can
[run the search as a loop](src/inline.rs). Only the index travels back.
The other arguments stay live, so a branch in the loop must keep any
field it captures across retries. The successful arms pass their results
through the original join, where the caller can take them apart.
When the initial index and every retry fit in 61 bits, the loop carries a
small natural. A conversion of that position to `Nat` can use it directly.

A search needs one outside call and a test that still has both arms after
substitution. For example, the item or fallback in `xs.get(i).ok_or(0)`
reaches the comparison as a block parameter. After the search, the function can still
read the item it found.

The search tests inside the body, so its back edge jumps without a test.

A caller that reads just the third field of a packed item can leave out the
others, even if the function returns a default record when the index is too
large. A join passes the fields from the first one the caller reads to the last.
A loop keeps all its parameters.

One branch can pass a record unchanged while the other constructs an
updated record. If the test block already read every field in order,
the unchanged branch can pass those values. If the test follows a short
loop, it can also use fields read just before the loop. Every path into
the loop or its exit must go through the block that read the fields.
Both paths then supply the same fields to the join, so the updated
record needs no allocation.

When copying word arithmetic the compiler can see constants that were
arguments before. In `(x + a) + b` with two known offsets it adds them
once at compile time, wrapping at the word size. Equal word expressions
close together in a block can use the same result. A bit for each of
256 slots lets the compiler clear the table in four words.

In pure code, two nearby calls to `at(xs, i)` can share one bounds check and
one load. When building a block, the compiler reuses a scalar result if the
function and its arguments are the same. It looks back up to 16 instructions,
as it does for fields.

In `if i >= xs.size() then 0 else at(xs, i)`, the caller has checked the
index before entering the second arm. After copying `at`, the compiler
[recognizes the same comparison](src/inline/guards.rs) there. It gives
equal expressions the same name along that edge, using the same table as
[loop optimization](src/loops.rs). It stops at a write because the length
might have changed. Each arm has only one way in, so the compiler can jump
straight to the read and leave out the fallback.

In `xs.get(i)`, then some work, then `xs.set(i, x)`, both calls check the same
index. If every path to the second check leaves the first the same way, the
compiler skips it. The update then always happens, so the program can take the
item out of the list before the work. An item that is itself a list can then
grow in place. Otherwise each step would copy all of it, which takes quadratic
time overall.

In `swap({x, y}) -> {x: y, y: x}`, the caller often has just made the argument
and reads the result right away. After the copy, a read of a field from a record
that the caller made becomes the value itself. If nothing else reads the record,
the compiler leaves it out.

When adding up the cost of a function, the compiler checks whether it
still calls itself. A bound on a natural can rule out the arm that would
hash its higher digits. The function can then disappear into its caller.
A function that still calls itself or that another function in the same
cycle called first needs its own body. Because callees come first, the caller knows
which arguments they borrow and which registers they change.

The compiler keeps the bound of each argument in the order the function
receives it, even when a record becomes several arguments. If every call
passes a small number, the parameter needs no reference count. If every
call passes a 16-bit natural, adding two such parameters needs no test.
A recursive call can pass the same value, or a natural that cannot grow.
For example, calling `walk(xs.size())` and then `walk(n - 1)` keeps `n`
small at every step. In the arm where `i < limit`, the next call can pass
`i + 1` and still stay within `limit`. For a probe at `(i + 1) & mask`, the
next index fits in as many bits as the mask. If the mask is
`U64.wrap(xs.size() - 1)`, the index fits in a small natural even when
the length of `xs` is unknown.

A natural `n - 1` stops at zero, which takes a branch. It's a plain subtraction if an
earlier test rules out a smaller `n`, as in `if n == 0 then xs else drop(n - 1, xs)`. The
test can also compare the two numbers themselves, as in `if a < b then b - a else a - b`.
No test is needed if the bounds of both numbers are far enough apart, as in
`64 - n % 64`.

Before inlining, each jump or call can pass on the bounds that hold on
the way to it. For example, in `if n >= 12 then 0 else down(n)`, the call
passes a natural number of at most 11. The bound on the parameter of
`down` has to include what every call passes, including recursive calls.

The compiler keeps the [path](src/range.rs) to each block as it follows
forward jumps. Where two paths join, the block links back to the last block
they have in common. The inliner, loop placement and number bounds each
build these links for the code they see. The emitter uses the links left by
number bounds. A loop can pass the same length back unchanged, but a counter
that changes can't keep the bounds of its first value.

On the way into a loop body, `i < n` for naturals bounds `i` from above
and `n` from below. In particular `n` must be positive. The same comparison
also rules out `i == n` and `n <= i`. The inliner keeps track of which of
the three orderings are possible when it checks for a repeated test.
A comparison of doubles can also be unordered, so it doesn't use this
rule for doubles.

When every call passes a record made in the same place, the compiler can
look up the values of its fields there. A field can be constant even if
the record changes on every call. For example, two lists of different
lengths can use the same hash seed. The compiler can evaluate arithmetic
on that seed as it copies the instructions, including arithmetic that
wraps at 64 bits.

[List lengths](src/inline/sizes.rs) follow arguments and results before
inlining. A jump gives a length to a block parameter in the same way that
a call gives one to a function parameter. For instance, a call can pass
a list of 32 items and each recursive step can pass the list with two
items swapped. The swap preserves the length, so every call sees 32.
A return can pass the same length back to the caller.

Joining two lists of four items gives eight. Taking the first six of
that list gives six. When a traversal uses the slice directly, its length
is the smaller of six and the length available. The compiler follows
both forms. A filter can shorten its array, so the compiler leaves
that array's length unknown.

The compiler follows these dependencies until the bounds stop changing.
If it reaches its limit first, it discards them. If two calls pass
different numbers, the parameter can still have an upper bound.
When every caller passes an index below eight, inlining a getter on a
list of eight items removes its bounds check.

In `if x <= i then xs.set(i, x) else xs`, the store runs only when `i`
is an index in the list. So a natural `x` fits in a word too. The same
solver joins writes to all lists of naturals, including writes through
aliases. If every item fits inline, replacing one needs no release.

When copying a call to `half(n) -> n >> 1`, the inliner may already have
replaced `n` with 32. It then emits 16. A comparison of known numbers can
also tell it which arm to take. It looks up each operand by its distance
from the end of the code. A block parameter can throw off that count,
so it checks the value number before using the instruction.

A copied body can have different types from its caller. A record can stand for any
other record and a numeral for any integer type. Another value passes through the
parameter of a new block, which has the type that the code after it expects.

### Returning a range

A [shifted range](tests/programs/fusion/series.fn) can cross a call as
its first number and its length. The [inliner](src/inline/series.rs)
checks that every call immediately takes the length and every other use
reads an item. The length keeps its value number as the second result.
The caller adds the index to the first number at each read. The builder
still checks that the length fits, even though it no longer allocates.

### Folding a list as it grows

In [`value(series(n, 1, []))`](tests/programs/fusion/append.fn), each
recursive call adds one number to a list. The [inliner](src/inline/streams.rs)
makes one loop that passes the state of the fold in place of the list.
It starts with 7. Where the builder would append `x`, the loop passes
`v * 3 + x` to the next step. If the caller needs the length too,
the loop counts the items and returns both answers.

If the builder [skips an item](tests/programs/fusion/skip.fn), that
step passes the current state and length on unchanged. The two paths
meet before the jump back to the loop header. They can give different
arguments to the next step of the builder. If the builder itself
[reads the length](tests/programs/fusion/append_by_size.fn), the loop
keeps the count even when the caller only wants the fold.

[Two folds](tests/programs/fusion/several_folds.fn) can take the same
points. The loop carries the sum and the hash in separate parameters.
A field that both read needs just one calculation. The compiler checks
that all the folds run in the same block after the call that starts
the list with `[]`. If a branch could skip one of them, or a caller
needs the points in reverse order, the list stays.

[A recursive reader](tests/programs/fusion/recursive_state.fn) can
carry a record from one point to the next. The loop passes its fields
as separate arguments, just as it does when the reader takes two
arguments or folds into a pair. Each step computes both new fields
from the old ones. The empty case gives the answer when the builder
finishes. The caller can give the reader its initial numbers directly
or through a function like `with_record`. A length read between readers
takes one of the result slots.

### Folding a tree as it grows

In [weight(grow(n))](tests/programs/fusion/tree.fn), only `weight` reads
the tree. The [inliner](src/inline/trees.rs) makes a version of `grow` that
returns a weight. At each constructor it follows the tag tests of `weight`
and uses the answers for the children. Two equal calls in the same block
share one answer.

If two folds read the tree, the builder can return both answers. In
[two_folds.fn](tests/programs/fusion/two_folds.fn) it returns the leaf
count and the sum of the leaves. Each recursive call passes both numbers
back in registers. The first fold must immediately follow the builder
so that its instruction can hold the extra result.

The calls can have branches, loops and other work between them. Every
path out of that work must reach the fold. The fused call stays where
the tree was made. The fold must read every recursive field. A fold that
skips a child might save a large calculation.

For a natural sum such as `n.times(seed, |s| s + weight(grow(k)))`,
the builder checks whether the step reads `s` only for the final addition.
If so, it keeps the test for zero steps. For a positive count, it emits
`seed + n * weight(grow(k))`. The two calls can then fuse as usual.

### Repeating a map

In [`n.times(xs, .map(rotate))`](tests/programs/records/repeat_map.fn),
each item goes through all `n` rounds before the next item starts.
For a packed record of numbers or booleans the inner loop carries the
fields as parameters. The outer loop reads and writes each item once.
The map must be the whole step. A subsequent `reverse()`, for example,
would change which item belongs at each index.

### Computing unchanging values before a loop

In `row.with_index().map(|(j, x)| x + b.get(k * n + j).ok_or(0.0))`, the loop
over `j` changes neither `k * n` nor the length of `b`. [One pass](src/loops.rs)
moves both to the block before the loop, or before the outermost loop that
doesn't change them. Inside a loop, it computes a value that repeats once. It does
the same in a function that calls itself or that a loop calls. The
pass moves arithmetic, global constants and lengths, which can't fail even if the program would
have skipped them. An exact shift to the left stays where it is, since it could
make a number too large for the memory. A read of a list stays after the test
that proves its index fits. A length that only the next comparison uses
stays too, because the machine can compare with it in memory.

In a loop over `xs`, the counter is less than `xs.size()`, so the length is
positive. A natural index `i % xs.size()` is then always in bounds. When
the same length supplies the loop bound, the divisor and the check, the
compiler can remove the check and its fallback arm. It can also share
the read if nothing writes to the list. For example, an inner loop
over columns can read the previous row once before the first column.
The read must stay inside the outer loop, where the grid has a row.

The pass keeps the instructions of a function in order otherwise, and numbers
the values again. A function without a loop is left alone.

### Carrying earlier terms

When a function of one `U64` combines its results at `n - 1` and `n - 3`,
[a loop](src/inline/recurrence.rs) can carry the last three results.
The compiler follows the tests on the index until it reaches a path that
all larger indices take. It checks each initial term separately. Every
recursive call must read an earlier term at a fixed distance. For example,
a call at `n - 3` when `n` is 2 would wrap and rules out the loop.

The loop can compute terms that the original calls skip, so the arithmetic
must have no effects and cannot fail. It tests the index before adding 1
so it can stop at the largest word. At most eight initial terms become
loop parameters.

### Checking an interval once

A recursive function that advances from `i` to `end` may read or update
both `xs[i]` and `xs[i + gap]`. When `i < end` and `end + gap <= xs.size()`,
[one loop](src/inline/windows.rs) can take the successful arm of every
lookup. For several fixed offsets, the largest one determines how much
room the loop needs. The loop can stop at the first unequal pair of items
and return its current result. Calls that fail the initial test run the
original function, including its out-of-bounds cases.

With one outside call in a loop and a result that travels in one piece,
the caller can [run the counted loop itself](tests/programs/records/fold_windows.fn).
It checks the order of the indices first, then the upper bound. Either
test can send it to the original function. Both paths take the same
arguments, including the fields of any record already split for the call.

The first update can take a private copy before entering the loop.
The reference counter still checks whether the next iteration needs
another copy. For example, a function may keep the previous list to
read alongside the updated one.

### Counting the rows and columns of a grid

`List.range(n * n).map(|i| at(i % n, i / n))` divides its counter in every step.
When a loop counts from 0 and divides its counter by a value from outside,
[the same pass](src/loops/cells.rs) gives the loop two more parameters for the
quotient and the remainder. Each step adds 1 to the remainder. If that gives the
divisor, the remainder returns to 0 and the quotient goes up by 1. This works for
any natural divisor. A divisor of 0 or a large one is never reached, so the
quotient stays 0 and the remainder equals the counter, as the division would give.

### Doing several steps at once

In `List.range(n).fold(0.0, |sum, k| sum + at(xs, k) * at(ys, k))`, the steps differ
only in which items they read. On x86-64, [another pass](src/loops/lanes.rs) adds a
second version of the step before the usual one. It does four at once, with a
vector of four doubles in place of each double.

First it tests that all four steps would take the usual path through the loop. The
index grows by 1 in each step, so its first or last value decides a comparison for
all of them. If a test fails, for example near the end of a list or the edge of a grid,
the loop does one step as before and then tries again. An index such as
`x.min(width - 1)` gets a test that all four are within the limit.

The tests also show how many more steps are safe: the least distance from an index to its
limit. So an inner loop repeats the new step that many times with one comparison each.
It computes each index just before the read that needs it, which leaves registers free.

A loop over bytes does 16 at once, in lanes of 16 bits. `U8.wrap((x.to_nat() * 3 + y.to_nat()) / 4)`
computes with naturals of any size, so the pass keeps the largest number that
each value can be. If one could need more than 16 bits, it leaves the loop alone.

Results are the same as one step at a time gives. A sum of doubles depends on the
order, so the four items of a vector are added to it one by one. A step can't write
an item that a later one reads. The pass leaves a loop alone if the step has a call
or an inner loop, or if an item decides its path.

Vectors need AVX2, which x86-64 processors have had since about 2013 to 2015. A target says
[whether it has them](src/target.rs), and arm64 doesn't yet. A [vector type](src/ssa.rs)
is a type of SSA value like any other. It shares the registers for doubles, takes 32
bytes on the stack, and no call comes before its last use, so nothing has to save it.
One with the same item in every lane, such as a constant, is made once before the loop.

### Passing the fields of a record

[A summary](tests/programs/records/summary.fn) has nine fields. The caller
reads one and passes the summary to a recursive function that returns one
of its arguments. The caller reads two more fields of that result. Before
choosing what fits in registers, [group](src/inline/project.rs) the values
that meet at a parameter or a return. The three field reads tell the
builder what to put in the record. A store into another record or a list
keeps every field, as does a use with an unknown layout.

A function that isn't copied often makes a record only for its caller to read a
field or two. In

```faun
place : (List(Nat), Nat, Nat) -> Place
place(xs, x, i) -> xs.get(i) is (
  Ok(y) then if x == y then Found(i) else place(xs, x, i + 1)
  Error(_) then Free(i, "end")
)
```

every path returns a record that `place` has just made. So it
[returns the fields](src/inline/unpack.rs) instead. Up to four go in registers, and
up to four more in a fixed place in memory. A function that takes a record of the
same type stops at four, since it can often write the new one over the old one. The
tag counts as a field, and a variant with fewer fields than another fills the rest
with zeros and empty lists. Its callers know about this, because they come later.
Each makes the record again right after the call. Usually it only reads fields, so
that record is left out too.

A block parameter, a function parameter and a call result all use the same list
of field numbers and types. A loop that folds input lines into a record can
carry just the fields and make the record on success, after checking for an
input error. If a jump around the loop now passes a fresh record as one of
those fields, the compiler tries to take that record apart too. Only block
parameters can change this time.

As it writes a block with the new parameters, the compiler checks the jumps
to it. If they all pass the same value for a parameter, the block can use
that value directly. For example, in `if flag then {x: p.y, *p} else p`,
both arms pass `p.y` for `y`. Once the fields are separate, only `x` needs
a parameter. A loop header keeps its parameters because the jump back
to it hasn't been written yet.

A parameter stays whole if an instruction needs the record, such as a call or
a list that stores it. A function can take just the fields that it reads,
usually up to seven parameters in all.
A recursive call passing a fresh record can use stack slots for the extra fields.
It can then reuse those slots on every step. If the base case returns the original
record, the compiler can still pass its fields. It takes the types of the fields that
nothing reads from a record of that type that the function makes, unless the first field
is a tag that could select another layout. It passes them in
declaration order, so they can meet the fields of another record or go
straight to the caller. [Rotating a triple](tests/programs/records/rotate_fields.fn)
then needs no allocation. A result with more than eight fields still needs
a record at the exit. If the recursive step builds a record for both
the next call and an exit, the exit can build it from those same fields.
The recursive path then needs no allocation. The compiler skips this
move in functions with loops, where the exit could run many times.

One branch can build a record while another has one from elsewhere. In
`items.get(i).ok_or(missing)`, a list read passes on an item and the other branch
builds `missing`. The branch with the item then reads the fields that the later
code uses, or all of them if the function returns the record. The fallback record
is never made, and [the item](tests/programs/records/read_or_build.fn) needs no
reference count of its own. If the later code looks at a tag, the record stays
whole, because another variant may lack the fields.

A result that holds a record comes apart too, with a status in front of the
fields. The status is the error, or zero if there is none. An error comes with
zeros and empty lists for the fields, and the caller releases none of them after
testing the status. If a caller needs the whole result, such as to store it in a
list, it puts the parts back together on the path where the call succeeded.

When a function returns a record of the same type as an argument,
it can often overwrite that argument. The compiler therefore favors
returning the fields only if they fit in registers. When the function
already takes the fields separately, it has no record to overwrite.
It can then return up to eight values. At a join, splitting a pair such as
`(state, next)` can reveal another fresh record in `state`. The compiler
can pass its fields on through the join too.

The caller reads just the fields the function uses, even if a branch would have
skipped some. That's only possible for a type with one constructor, since another
variant may not have the field.

In a cycle of functions, one caller comes before the function that it calls. The
function then takes its parameters whole, but it can still return fields. In a parser
where `value` calls `array` and `array` calls `value`, either can return what the other
did. So the compiler first looks at every function whose result could become the result
of `value`. If all of them make their records themselves, they agree on the fields, and
each returns those once its turn comes.

For a result that can fail, the compiler follows the returned value back
through jumps. In `(a, b) = check(parse(input))?`, the caller takes the result
of `check` apart. If it makes a new pair from `a` and `b`, the result of
`check` can have its own layout. In `return check(parse(input))`, the two
functions need to agree.

The node of a tree usually stays a record because another node stores it.
Two pairs in `((x, y), z)` have the same number of fields too. The inner
pair can come apart after a test of the outer result.

### Filling a field later

In `merge(...) -> Link(x, ls.merge(right))` the recursive result only goes into
a field of the new record. The compiler [makes the record first](src/inline/holes.rs),
with that field empty, and passes the address of the field to a second version
of `merge`. The call then comes last, so it becomes a jump. A long list no longer
needs a stack frame for each item, and a node can go in the storage that the
matched node just gave back.

Each arm can fill a different field. An arm that returns the recursive result
as it is passes on the address that it got. In `(Link(x, first), second)`, the
second result goes straight to the caller. A call whose result is also used
elsewhere keeps its place. In `Node(right.mirror(), x, left.mirror())` only the
last call can move.

### Building a list from its start

In `double([x, *rest]) -> [x * 2, *double(rest)]` nothing can go in the list
until the recursive call returns. The compiler moves the body to [a second
function](src/builder/collect.rs) that also takes the items so far. It appends
`x * 2` and then calls itself, so the call becomes a jump. `double` now only
passes an empty list to it. A long list no longer needs a stack frame for each
item, and items go at the end of a list with room to grow.

Here the result also has as many items as the argument. If each step adds the same
number of items, and only the end of a list stops the recursion, `double` passes a
list of the final length instead of an empty one. Each step stores its items at the
position that it reads from. With several lists, as in `pairs([x, *xs], [y, *ys])`,
the shortest decides the length.

An arm can add several items or a whole list at each step, or return the recursive result as
it is. An arm without a recursive call returns the items so far, followed by its
own list. If there are none so far, it returns its own list without a copy.
The call stays where it is if something else reads its result, or if other calls
come after it.

### Releasing storage

A list points at its length and a record at its first field. The word
before it holds a count and a kind. The kind distinguishes flat storage,
lists of pointers, lists with large numbers, lists of items with several words and
records. The word before that gives the
allocation size of a list. A record doesn't need it, because its kind also says
how many words it has, which of them to count and which constructor it has. A node
of a linked list takes three words. In SSA, the index of the constructor is still
field 0. [`Tagged`](src/ssa.rs) says which types have one, and a target keeps it in
a byte before the value. A record with more than 16 fields has the bitmap after its
fields, and a type with more than 256 constructors has the index as a field.
Literals have an all-ones count word and never change. When a constant
is ready, `pin` gives it and everything in it the same count word. Code that
uses a constant or a literal then does no counting.

The usual path of counting and allocating is part of each function.
[memory.rs](targets/memory.rs) lowers a count, frees a value without counted
fields and takes a record from its free list. It also takes the fields of a
matched record, and adds to their counts if the record is shared. The rest,
such as an empty free list or a value with children, jumps to a call after the
end of the function. That call saves the registers whose values are still
needed and those that callers expect the function to leave alone. This makes
programs about 14% larger, but they run a tenth fewer instructions.

The helpers in [heap.ops](targets/runtime/heap.ops) have the same short paths.
A `cold` helper saves the registers it changes except those that take its
arguments. Its caller already accounts for those when it passes the arguments.

When a value with children dies, `release` takes one child at a time,
clearing a bit or shortening the list. If the child dies too, a link to its
parent replaces the count of a list, or the child in a record, and `release`
follows the link back later. A list whose items have several words first moves the
pointers that nothing else uses to its start, so what is left is a list of
pointers. A parent goes before its last child, so it needs no link. Even a long
chain takes constant stack space. Values are immutable and a new aggregate can refer only to
existing values. An in-place update is safe only when no other
reference can observe it. These rules keep the graph acyclic.

After 4096 fields or items, `release` can leave the rest of the structure
until an allocation finds its free list empty. If one structure is already
waiting, it finishes freeing the other. For example, a loop that builds
and drops several tables can reuse their rows on its next step. Letting
many tables wait can keep most of their rows out of the free lists.
A program that drops a large tree just before it exits can skip most of
the work. Until the rest is freed, what it refers to counts as shared,
so an update of a part that the program kept can copy it once.

A small allocation takes an object of the same size from a free list. Lists
have a free list for each multiple of 16 bytes, and records for each number of words.
When the list is empty, the allocator takes a batch of whole objects from
the arena. It returns the first and links the rest through their count words.
The batch holds a power of two objects and takes at least 1 KiB and less than
2 KiB. Fresh and reused objects get their count and kind in the same place.
After its first batch each size takes them from a stretch of its own, which has room
for 32, so that a tree built in one go doesn't have other sizes between its nodes.
An allocation of over 32 KiB has its own mapping. Above 1 KiB, sizes round up to a power of
two so that a later list of a similar size can use it. Pages that nothing
touches take no memory. Mappings above 32 MiB go back to the operating
system. On Linux, `advise` asks for huge pages of 2 MiB, which avoid most page
faults. If the first one of a mapping isn't there, the program stops asking,
because Linux would look for room again each time.
A list that outgrows its mapping keeps its pages on Linux. `extend` moves them to a
mapping twice as large, which copies nothing and never has the items in memory twice.
It leaves the copying to `move_items` if a freed list of the new size is there to use.
Otherwise a program that grows one list after another would leave each of them behind.
Each mapping has 64 KiB to spare, so that large lists don't all start at the same
distance from a multiple of 1 MiB. Without that, Blur took twice as long.
Building with `TINY_STRESS=1` overwrites discarded payloads.

### Item sizes

A `Bool`, a `U8` and a byte of a string take one byte in a list. A `U16` takes
two, a `U32` four, and any other item takes a word. The size comes from the
[representation](src/ssa.rs) of the list. List helpers take this size
as their last argument. To append or prepend an item, the helper makes
room and the ordinary SSA store writes the item. A scalar update with a known
type uses the same bounds check and store as a flat record update.

If a loop fills a list with a choice of names such as `"red"` and `"forest"`,
`names.count(|s| s == "red")` can compare their numbers instead.
Before inlining, [project.rs](src/inline/project.rs) groups a list with its
items, the names compared with them and the values they pass to and from
functions. A recursive call uses the same numbers as its caller. Each name
takes one byte for the number if readers compare names and one for the length
if they measure them. If either would overflow or any caller needs the full
string, the entire group keeps the ordinary pointers.

In `xs.concat(ys)`, the caller gives up one reference to `xs` and keeps
`ys` live through the call. A private `xs` keeps its claims on the old
items even if it needs a larger allocation. When the items are pointers,
only the ones copied from `ys` need new claims. A shared `xs` needs a
copy and new claims for its items too.

A list that goes after another often has no other use, so the compiler doesn't build it.
`xs.concat([a, b])` and `[*xs, a, b]` append up to four items one at a time. In
`xs.concat(List.repeat(0, n))` a loop stores the items at the end of `xs`. In
`[a, b, *xs, c]` the first list starts with room for `xs`. And in `xs.concat(ys.slice(i, n))`
the items come straight from `ys`.

A record, a tuple or a value of a tagged union takes a word per field in a list, side
by side, if a tag and the fields need up to seven words. Fields can be strings and other lists. In
`[Ping(1), Say(2, "hi")]`, each item takes three words: the tag, the number that
both have, and the string of a `Say`, which a `Ping` leaves zero. Word `i` of an
item is field `i` of the same value on the heap. A
type with two or more pointers that are over half of its words takes a pointer per
item, because copying such an item costs more counts than sharing its box.
Two constructors can share a word only if both have a number there, both have a
string or list, or both have a record of the same type. So
`[Text(Str), Size(F64)]` takes a pointer per item, and so does a type
that contains itself outside a list. A type with pointers also stays behind one if a
declared type has a field of it, as in `Device(Packet)`, since its values often move
whole between that field and a list. The choice depends only on the declaration, so
the front end makes it before inference ends. `Builder::resolve` finds which words
hold pointers once the arguments of the type are known.

In `Map((Int, Int), v)` each entry of the map is a `Filled(k, v)` that holds a pair. The
entry has the two numbers in place of a pointer to the pair, and so does a node of
`SortedMap((Int, Int), v)`. An empty value, as in a `Set`, takes no word at all. The
types of `k` and `v` are known only after the front end has built code that reads the
fields of an entry. So once `Builder::resolve` has the types of a function,
[members.rs](src/builder/members.rs) writes it again with the fields in their new
places. It makes a pair again where something needs all of it, which is rare, since most
code compares the two numbers. A type keeps the pointers if its items would need more
than seven words. `Types::holder` decides this once for each type with known arguments,
and a program without such a type skips all this.

A linked list such as `Numbers : [End, Link(U32, Numbers)]` can also be a list, with
the numbers side by side. A long one takes less memory and a loop over it follows no
pointers. But `Link(x, rest)` copies `rest` if something else still uses it, and a
cell for each number could share it. So [chains.rs](src/front/chains.rs) reads the
tokens of the functions in the file that declares the type. Each `Link(x, rest)` must
be a step of a loop, which is a function that calls itself or a lambda that gets
`rest` as a parameter, and nothing else there can use `rest`. Only the representation
changes. `Types::stored` gives the type of the list, and the patterns and
constructors of `Numbers` read and build it. A file without such a type skips all
this. Lists of up to about 1,000 items often take longer this way, since a cell
can reuse the one that a pattern just matched.

A recursive function can build a list of points for another function that sums
only their `y` coordinates. If the sum needs the points in reverse order,
the list must stay. [Before inlining](src/inline/columns.rs), every read of a
field reserves a slot for it in all lists of that width. `Words` gives the
offset of an item once we know the number of slots. A pointer field keeps the
whole item.

The tag of an item can go too. A map keeps its entries in a list of
`[Filled(k, v), Removed]`. If a program never removes an entry, each item is `Filled`.
[tags.rs](src/inline/tags.rs) goes back from each value that code stores as a tag, through
the calls, the arms and the records that it can come from. If all of them are the tag of
the first constructor, no list of that type has a word for it, and reading the tag gives a
constant. In `Removed then Removed` the arm stores another tag, but the program only gets
there from an item that has it. So that one counts only if a list can hold it already.

A list with no pointer fields can use less space. Before inlining, the same
bounds that check arithmetic give the largest number stored in any field.
Each field takes one, two or four bytes if every store fits, with a bit more for the
sign if any field is an integer. Otherwise each takes a word. All lists of the same
kind of record agree, so passing a list to a function or returning it never needs a
conversion. For example, three `U8` fields can take three bytes per item. Two types of
records can share a kind, which only makes their fields as wide as the wider ones.

`Read` and `Store` access one field, so reading an item doesn't allocate, and `update`
writes only the words that change. An arm of a match reads the fields that it
uses. A record needs an allocation only where something asks for its
address, such as a call that can't take its fields. The kind of a list says how many
words an item has, which are pointers and which have held a large number.

In

```faun
Body = {position: Vec3, velocity: Vec3, mass: F64}
```

each `Vec3` is a declared record that a list could hold side by side. So a `Body` has
the seven numbers in it and no pointers, and a list can hold those side by side too.
Reading `body.velocity` reads three
fields and gives a record that needs no allocation of its own unless something
asks for its address. [`member`](src/front/records.rs) finds where each field
starts. A record keeps pointers to its small records if it would need more than
16 words without them, and so does a constructor with fields.

An `update`, or a `map` or `map_with_state` over a whole list that preserves
the item type, can make the list private once. Each step takes its item with `MoveItem` and fills
the same slot before anyone can read it again. This lets
`rows.update(i, .append(x))` grow a private row in place. For flat records,
the loop reads the fields and stores only the ones that change. A callback
that captures the list still reads the original, so the usual ownership
rules make a copy in that case.

In `xs.swap(i, j)`, both items stay in the same list. Once the list is
private and both indices are in bounds, swapping the words preserves
every reference count. For one or two words per item, the emitter
can do this directly with the list in a register. A shared list still
takes the usual copy before the swap.

A later use can decide what `[1, 2, 3]` holds. Until then its value has a type
variable for the items, which `list_layout` makes and every list made from it
shares. The builder reads the sizes from these variables when it finishes the
function. A list that goes to or from another function has to have a size by
then, so its numerals become `Nat` if nothing has decided them. A constant that
only lists numbers has no size of its own. Each use makes the literal again.

### Dropping the start of a list

In `f([x, *rest]) -> g(rest.append(x))` a private list can keep its items
in place. The runtime drops the removed items and slides the header
forward, saving a pointer to the original allocation. If the first step
removes less than a word, the runtime copies the remaining items once
to make room for that pointer. Taking a prefix of a private list drops
only the discarded tail. Shared lists keep their original contents.

When `rest` is empty and the header can't slide freely, the runtime drops
its reference to the list and returns a shared empty list. Its length is
zero and its count is the same as a literal's. No item type needs a
separate empty list.

In `[x, *rest]`, the header can slide the other way. When it runs out
of room, the runtime copies the items to the middle of a larger buffer.
That leaves room at both ends, so even alternating between adding items
at the start and at the end builds a private list in linear time.

A program that fills a table often makes each row like that, as in `[0, *row.map(f)]`.
Copying the row would take as long as filling it. So if [share.rs](src/share.rs) sees that
a new list gets an item in front, it makes the list with room for one. It also does this
in a function if a caller puts an item in front of the result. A list of bytes gets no
room, because moving a short one takes only a few steps.

### Numbers and reference counts

Small allocations share a [word arena](targets/runtime/heap.ops). When it fills, the allocator maps at least
1 MiB, and at least as much as it has so far. Linux can then use huge pages, which
save time when a program reads all over a large heap.

Formatting a large integer uses the result buffer for scratch space.
Printing it directly borrows free space at the end of the arena until
the output buffer has its copy. General closures are still unsupported.

### Integers

An `Int` or a `Nat` between `-2^61` and `2^61` is stored as a machine word.
A larger one points to its 64-bit digits, with its sign in the four highest
bits of the pointer. To add two numbers, the program adds the words and
tests whether the result is in range. Adding anything to a pointer gives a
result out of range, so this test also covers the operands. When it fails,
code after the end of the function calls a routine in
[big.ops](targets/runtime/big.ops). The emitter omits the test when the operands are
known to be small, such as a list length plus one. A pass over the instructions
of a function computes the least and the greatest value of each result, as
[range.rs](src/range.rs) describes. In `(a * 7 + b * 3 + 128) / 256`, where `a`
and `b` are bytes, no step needs a test. Each result keeps its own bounds. A
function that returns a tag and two indices can have a different limit on
each index. A recursive call that returns all three unchanged adds no
possible values to those of the base cases.

In [wrap_first.fn](tests/programs/numbers/wrap_first.fn), the only use
of `n + 2` is to take its low 32 bits. When placing reference counts,
the compiler sees that the sum may be large and has no other reader.
It can add 2 to `U32.wrap(n)` and never allocate the sum. The same
holds for a product. The program also prints `p` in full, so that sum
has to keep all its digits.

A loop that only ever replaces a number with small ones, or keeps it, has a small
number there. The position in `xs.find_index(f)` is one, so the loop has nothing
to release on each step. The pass then bounds the loop's arithmetic again, because
it read that before the jump back.

A test can bound a number too, but only in the code that depends on its answer. After
`if left >= heap.size() then return heap`, no later use of `left` needs a check or a
reference count. Nor does `i`, if `left` is `2 * i + 1`. The pass keeps these bounds
with the blocks that they hold in, and the emitter goes back to the wider ones elsewhere.
It does the same for a word tested against a small number, such as the index of a loop
over ten items.

Before inlining, [sizes.rs](src/inline/sizes.rs) bounds how large an
integer can be. It keeps the exact limit, because rounding it up to a number of bits would
let `average(a, b) -> (a + b + 1) / 2` grow each time it gets its own result. The bound of a number that can be negative is that of its distance
from zero, and a number read as a `U16` or another small word has that type's limit. Each argument to a function contributes to the bound
on its parameter. Each result takes its bound from the corresponding return
value. Each field takes its bound from every write to that field, by record
template and position, or by width and position for packed lists. Fields
that share a slot in the table can only widen one another's bounds. If the
bounds do not settle, the compiler discards them.

A number that grows in a loop or a recursive function has no such bound. But if
it starts below `2^57` and each step adds less than `2^8`, it takes `2^49` steps to
reach `2^58`, so the pass takes that as its bound. Counters and distances in a
list, as in Edit Distance, are then small. `range.rs` uses the same rule for a number
that each pass of a loop keeps, resets or changes by such a step. A loop that counts
matching items then needs no checks.

Most programs take the size of their problem from an argument, which could be any
number. If `main` first makes a list of at least that many items, it can't go on with
a number above `2^40`. The pass then has the program read the argument with `arg_size`,
which ends the program there, so the number is small in the rest of it. If the list has
`n * n` items, such as an image `n` across, `arg_side` ends the program at `2^20`. The list
can also come from the start of a function that `main` calls. Nothing that others can
see may come before it.

The same limit bounds the length of every list, and a counter that a loop tests against
one. Another counter that starts at 0 and goes up by at most 1 in each pass, such as the row
of a pixel, can't get ahead of that one. `row * width + column` then needs no checks,
and the program needs no second copy of the loop for small images.

The emitter also omits the test on
a sum that is only used as a list index, as in `xs.get(k * n + j)`, because
an index out of range is past the end of the list.

On x86-64, `integer_part` first truncates a double with `cvttsd2si`.
NaN, infinity and overflow all give the least signed word. Like any
large integer, that word fails the small integer test and goes to the
helper. A conversion to a natural also takes this path for a negative
integer. The helper handles the fallback and numbers that need digits.

On x86-64, dividing takes much longer than multiplying. To divide by a constant,
the program multiplies by its reciprocal, as a 64-bit factor and a shift. The
result is exact for any small number. A `U64` can use all 64 bits, and then some
constants need a factor of 65 bits, so the program adds the dividend. A division instruction and the routine for
large integers each give both the quotient and the remainder.

A remainder of a sum is often a position that wraps around, as in `(x + 1) % width`. If
the sum is less than the divisor, or less than twice as much, the program finds the
remainder with comparisons and at most one subtraction, and skips the division. In
`gcd(b, a % b)` the processor would often guess those comparisons wrong, so only a sum
gets them.

Dividing an `F64` by a constant power of two, as in `x / 8.0`, multiplies by its
inverse, which is exact. `n.abs()` is the larger of `n` and `-n`, which takes no branch.

When the arms of an `if` only return the two integers that its test compared, as in
`if a < b then a else b`, the program computes the smaller or larger one with a
comparison and a conditional move. A processor often guesses such a branch wrong
in programs that look for the best of a few choices. Once a minimum is one
instruction, the pass that bounds each value also knows its limit.

### Counting references to large numbers

The digits of a large number have a reference count, like a list. Any `Int` or
`Nat` can be large, so the [walk](src/share.rs) that counts references to lists
also counts these. It skips a number whose bounds are small. The size of a new
list is small, because the program ends when memory can't hold the list. If that
size is `n * n`, then `n` is small too.

Counting must cost a small number little. The program tests the number first and
calls [the runtime](targets/runtime/big.ops) only for a large one. Often it needs
no test. In

```faun
total(a, b, c) -> a + b * c
```

the sum is the last use of the product. A large product fails the test of the sum
anyway, and the routine that adds large numbers then also releases it. The routine
receives a bit for each operand that it has to release. After `n > 0`, only one of
the two paths can have a large `n`, so the other doesn't release it.

A number read from a list or record that something else keeps alive borrows its
reference. It gets its own when something stores or returns it. In Graph, a loop
reads each vertex from a list that lives until the loop ends. Only the vertices that
the search visits next go into another list and get counted. A
number doesn't keep its list or record alive by itself, because then the record's
memory would come free too late for a new one. A read
can still borrow through a join with a literal fallback. The literal
lives until the program exits.

A list or record remembers whether it has ever stored a large number. The kind in
its header is zero until then, so releasing or copying one with only small numbers
doesn't look at its items. The header of a list also says which words of each item
can hold a number, because the bits of an `F64` beside a `Nat` can look like a
pointer. A record has a bitmap of its fields for the same purpose. Overwriting an
item tests the old number and releases it if it's large.

`Int`, `Nat` and each machine word are separate types, also inside lists and
records. For `x = 2` at run time, `x - 5` is 0 for a `Nat` and -3 for an
`Int`. A difference of two literals, such as `2 - 5`, must fit the type of
the expression. It needs an `Int` context to give -3. The type of a numeral
can be decided by a later callee. In [late_integer.fn](tests/programs/basics/late_integer.fn),
`signed` makes an earlier subtraction signed. For arithmetic in ordinary
functions the checker waits for the queue to empty before defaulting to
`Nat`. Constant initializers settle their dependencies immediately.

A record without an annotation is a plain record until something needs a
declared type. With `Shape = {count: Nat, delta: Int}` declared, the `delta` of
`{count: 0, delta: 0}` is a `Nat`, or an `Int` if the program passes the record to a
function that takes a `Shape`. The front end guesses that the record is a `Shape`
and gives it an open type, which a real `Shape` closes. If nothing closes it,
[inference](src/infer.rs) works out the types of its fields. After a wrong guess
the front end reads the program again with the inferred types.

A function without a signature has one type for the numbers in a record or list
that it returns. If one call needs a `Shape` and another a plain record, stock Faun
compiles the function twice, but this compiler refuses it.

The type variable of a numeral keeps the smallest word that can hold it.
For `n = 300`, a later call can use `n` as a `U16`. Passing it as a `U8`
is an error. Only ASCII characters fit a `U8`. An explicit `U8.wrap(300)`
still gives 44.

The [emitter](targets/x86-64/src/emit.rs) walks each function once, from its last
instruction to its first, and writes machine code from the end of the
image towards the start. A forward jump therefore knows its distance and
can be short. Only jumps back and calls to unfinished functions need
patching.

A branch whose condition is `a | b` takes the answer from either side. When nothing
else reads the answer, each side jumps to the right arm itself.

An `if` that only [chooses](targets/choose.rs) between two values, such as
`if a == b then n else n + 1`, uses a conditional move. Each arm can have one cheap
instruction. On random data a branch here is often guessed wrong, which costs more
than computing both values. The branch stays if the value is the index of the
next item in a loop or part of the address of a later read. After a branch the
processor can guess and start the read early, but a conditional move makes it wait.

Both targets share the [block walk](targets/flow.rs),
[instruction selector](targets/select.rs) and
[register allocator](targets/homes.rs). The first use it meets is the last to run, so it takes a free register there and
frees it at the definition. It prefers a register that no call changes
between the definition and the use. After that it takes one that the function
already changes, or one that callers expect every call to change. A pure
instruction whose result nobody has used yet is skipped. When no register is
free the value gets a stack slot. On x86-64 a value that the instruction right before
its only use computes can stay in `rax` or `xmm0` instead, which nothing else
holds from one instruction to the next. The emitter writes most functions without a
frame, and starts again with one if a value gets a slot. A function with stack
arguments or more than 64 values usually has a frame from the start.

On x86-64, if most of a large function lies in one arm of a test and every
way out of that arm returns, the emitter tries putting the frame there.
For instance, inserting into a tree may need slots only when the tree
needs a rotation. If a value from outside the arm needs a slot, the
emitter starts again with a frame for the whole function.

A comparison puts a small integer constant on the right. For example,
`2 < xs.size()` becomes `xs.size() > 2`, so x86-64 can compare the length
in memory with 2 in a single instruction.

When a jump supplies a known flag or tag for the next test, it can go
straight to the chosen arm. The jump still puts the other arguments in
the places that the arm expects. This also works if the test compares the value
with a number, as `n < 0` does, and when a jump passes a list or record to a
block that tests for an error.

In `xs.get(i).ok_or(0)`, the constant for a missing item goes after the function,
with the slow paths of arithmetic. A read inside the list then takes no jump.
Jumps cost more than their number suggests, because the processor fetches less code
at a time around each one that is taken.

Before the walk, [one pass](targets/homes.rs) over a function with loops counts how
many registers each loop needs at once for the values that it computes. At the
end of a loop, a backward scan of its blocks finds homes for the values that it
reads from outside. They leave as many registers as the loop needs. Once
only those are left, they get slots. The loop needs the most registers at one
point only, so a value that innermost loops read often can still take one of them.
In an outer loop, the values that innermost loops read come first, and
those that only the outer loop reads leave eight registers if it calls something.
A value that is live across a loop without being read there also leaves the
registers for what the loop reads from outside. An instruction can often read a slot
directly, but a result that lives in a slot takes extra copies on
every step.

The code after a loop can read a parameter of the loop, and expects it in one
register. If the loop needs no old value of it once the next one is there, the
next one is computed in that register, which saves a copy in each step. Between
the last use of the old value and the next one, other values can have the register.

In `if c then x + 1 else x`, both `x` and the result can have the same register. The
sum is computed there too if it's the last step before the jump, because the path that
still needs `x` is the other one.

The last free register goes only to a value that is read soon after it's
computed, and so do the last three for floating-point numbers. Many such values
can share a register, one after another. In long arithmetic, a value that
kept it would send all of them to the stack.

Faun calls pass the first seven words in registers. The SSA type picks
a general register or an XMM register for each argument position. A
pair of three-dimensional vectors fits in `xmm2` through `xmm7`.
When the callee keeps these arguments in registers, the emitter records
which ones. Callers put the arguments there directly, saving a shuffle
at entry. Further arguments keep their stack slots. An earlier call fixes
the argument registers for all callers. If the first call is recursive,
an unchanged argument can stay in its register when no other argument
needs it. For example, a tree insertion can leave the new key and value in
place all the way down the tree.

A tail call to the same function passes each argument straight to the
home of the parameter. A new value is also computed there if nothing
reads the old one any more. In `f(n - 1, b * 3)`, neither needs a move.

Results use `rax`, `r14`, `xmm0` and `xmm1` in order. The caller saves the
registers that the callee can change if the path after the call reads them. The emitter notes which registers
each function writes, and assumes an unknown function writes them all.
In `f(x) + x` the caller needs `x` after the call. If `f` leaves its
argument in place, the caller prefers that register for `x`. Other values
must leave it free or be saved while the call uses it.
When a jump passes a known tag, it can skip the test at the join. Only
the arm it takes decides which registers a call before the jump must save.

If a loop passes a number to the code after it, a call in the loop can
force a save and a restore every time round. When the call leaves no
register for the number and no innermost loop reads it, the number can
keep a slot in the frame instead.

Each helper has its own list of registers too. The build
finds it, along with the helpers that it calls.
A tail jump shuffles arguments into the registers and slots that the callee
expects. A jump to another function discards the current frame. A jump to
the same function keeps it and lands just after the prologue.

If the function starts with a short test, the jump back [repeats it](targets/flow.rs)
and goes straight to the rest of the loop, which saves a jump on each step. The emitter writes
the start of the function last. So the tail call leaves room, and the machine code of the
test is copied there once it's known. It has at most 15 bytes, or five instructions on arm64, and
no addresses relative to its own place. If the exit isn't written yet, leaving
the loop goes through the original test.

### Copying helpers on demand

The [list operations](targets/runtime/lists.ops), [heap](targets/runtime/heap.ops),
[integer arithmetic](targets/runtime/big.ops), [text and I/O](targets/runtime/text.ops)
and [startup](targets/runtime/system.ops) use the same word operations on both
targets. A helper takes up to five words in the ordinary argument registers.
It keeps the heap address in `r15` on x86-64 or `x28` on arm64.

Cargo runs the [lowering code](targets/lower.rs) when it builds the compiler.
The `.ops` files describe the helpers in terms of 64-bit words and byte
addresses. The build resolves system constants, removes unreachable arms
and assigns slots to locals and expression results. Two values can use the
same slot if they never need it at the same time. Helpers can use
the argument registers for values that die before the next call.
A fatal error ends the path, so no value needs saving across it.
A loop repeats a short test at its end, which saves a jump each time around.
One operation loads a word at an index, and one tests some bits of a word and jumps.
On x86-64, a test for zero uses the flags that the arithmetic before it has set. All
of this happens when Cargo builds the compiler, so it adds nothing to the build time
of a Faun program.
Then the [emitter encodes](targets/primitives.rs) these
[operations](targets/runtime/steps.rs) for each target. Helpers and Faun functions
use the [same operators](src/binary.rs), argument moves, result registers
and instructions for loads and stores. The compiler contains the
code of each helper and the positions of its calls.

To find a byte in a text, `same` compares 16 bytes at once and gives a bit for each.
`line.split(" ")` takes the places of all spaces in those 16 bytes from one comparison,
and for a longer separator it compares the next byte at 16 places too. A search can read
up to 15 bytes after the end of a text, so the arena leaves room there.

When a program calls a helper, the [emitter copies](targets/link.rs) that
helper into the image once. The calls in the helper join the list that the emitter is
working through. For example, growing a list can require allocation,
and allocation can require a system call. The emitter patches the calls
in the image. It writes no object files and invokes no external tools.

The entry code can call `main!` and exit directly. If the program reads
only the argument count, the entry keeps its address on the initial
stack. A program that uses the heap reserves a guarded stack with heap
state at its high end. A single complete output string can go straight
to the system with its optional newline. Interpolation can still use a
buffer to collect the parts of a line.

A program that runs out of stack prints `stack overflow` and exits with status 3.
The program installs a signal handler, which has its own stack below the guard.
The emitter includes it once a function calls itself or one with a lower number,
because every cycle has such a call. Any other fault still
ends the program with a signal.

### The arm64 target

The [emitter for arm64](targets/aarch64/src/emit.rs) works the same way, with 24
registers for values. Results use `x0`, `x17`, `d0` and `d1`, and none of these holds a
value between instructions. A call changes the link register, so the caller
saves it with its live registers, unless the function has a frame.

macOS only runs signed programs that `dyld` loads. The
[emitter signs them itself](targets/aarch64/src/macho.rs). They don't call libSystem
and make their own system calls.

### The WebAssembly target

Each value has a local of 64 bits, and the engine chooses registers. So
[this target](targets/wasm32/src/lib.rs) writes each function once from its start to its
end and shares none of the native emitter. A value that the next instruction uses stays
on the stack and needs no local. [flow.rs](targets/wasm32/src/flow.rs) turns jumps into
blocks and loops. It relies on the order of the code, in which each loop has one entry.

Large integers and reference counts work as in native code, so an address is the lower
half of a word. Memory starts with the state of the heap, then 1 MiB for the few
helpers that need a stack in memory, then the constants.

The build script lowers the [same helpers](targets/runtime) as for the other targets and
encodes them [for WebAssembly](targets/wasm32/src/helpers.rs). Each WASI function has a
number, like a system call. A module imports only those that the program can call.

### Testing expectations

`tiny-core test` compiles every `expect` in the package into one program. It
writes `+` or `-` for each, so the last one shows where a program stopped.

If some are false, the compiler [changes their source](src/explain.rs) and runs just
those again. `expect size(xs) == 3` becomes
`expect dbg(2, 1, dbg(1, size(dbg(0, xs))) == 3)`. Here each `dbg` has a number for its place
in the source, and the 1 after the first number asks for both sides of the comparison. The
second program [writes the values](src/front/expectations.rs), and
[`Failure`](../src/diagnostics/src/failure.rs) draws them below the code. `faun test`
uses the same drawing. A program outside tests gets no extra code for this.

The added calls can keep a type from being decided, as in
`Map.empty.fold(7, |n, _, _| n) == 8`. Then each false expectation compiles
on its own, and one that still doesn't compile appears without values.

### Checking changes

Run the workspace formatter, then lint and test the crates in this directory.

```sh
cargo fmt --all -- --check
cargo clippy --locked -p 'faun-tiny*' --all-targets -- -D warnings
cargo test --release --locked -p 'faun-tiny*'
```

The workspace limits functions to 40 lines by Clippy's count. To follow
a list operation, start at `sequence_call` in
[loops.rs](src/front/loops.rs). For a traversal, `pipeline` builds
one loop. `Input` describes the lists and the bound, and `Loop` holds
the block, accumulator and optional output list.

### Measuring changes

Builds use one thread. The `tiny` profile and static linking make tiny-core
itself faster. The other commands here use the ordinary release build.

```sh
just tiny-core
target/tiny/tiny-core build tiny/tests/programs/basics/fib.fn -o "$out/fib"
```

[The README](README.md#comparing-two-versions) shows how to compare two versions
of the compiler. Every build is a new process with a new source file. The
compilers run in random order on one logical CPU, and the OS page cache stays
warm.

`build --time` prints how long the compiler took to read the main file (`read`),
read the imports and find the tokens of every file (`load`), check and emit the
program (`compile`), patch the image (`finish`) and write the file (`write`).
Writing does not wait for storage synchronization.

## Demand-driven specialization

The compiler checks the specializations reachable from the entry point.

```sh
target/release/tiny-core build tiny/tests/programs/basics/imports/main.fn -o "$out/example"
```

In [the example](tests/programs/basics/imports/main.fn), `ops` exports `identity` and `apply`.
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
Only unresolved argument types trigger the guard against an unbounded cycle of new specializations.
All loaded files have their imports and exports checked. Use explicit
sibling imports such as `import ops {apply}` or `import ops {apply: run}`. `import faun {Reverse}`
and `import faun.combinatorics {product2}` import from the [packed
library](#library-types).

`import shapes {Shape.*, Size: Extent}` imports types. `Shape.*` includes the
constructors if `shapes` exports them. Each file is indexed after those it
imports, so the imports can't form a cycle. Records with the same fields are
one type in every file. [This program](tests/programs/imports/types/main.fn)
imports types from two files.
Loading and checking use one thread.

## Filter, map and sum

[double.fn](tests/programs/fusion/double.fn) doubles every positive number and sums the
results. [literal.fn](tests/programs/fusion/literal.fn) calls the same function on a list
with duplicates, zeroes and negative numbers.

```faun
result(xs) -> xs.keep_if(|x| x > 0).map(|x| x * 2).sum()
```

[The loop builder](src/front/loops.rs) reads operations in source
order. A range travels as its exclusive bound. A mapped value becomes
the input to the next callback. Each filter opens a branch around the
rest of the pipeline. A failed test passes the old accumulator to the
next iteration.

Before the loop, the builder looks ahead in the tokens for the operation that ends the
pipeline. A `sum`, `fold`, `any`, `all`, `count`, `find_index` or `size` takes each item in
the same loop, so the items need no list. The builder reads the first state of a fold
before the loop, and its callback after the others. A `find_index` after a filter still gets
a list, because the filter changes the indexes. At any other end, the loop stores the
accepted items in an output array and tracks their count. `map2` can also start a pipeline,
and so can [`running_fold`](tests/programs/fusion/running_fold.fn), whose last item becomes
another state of the loop. A `with_index` after a filter counts the items that passed it. If
the chain has a second one of those, the items before it go to a list.
A pipeline can use named callbacks or lambdas that capture scalars.
Fusion assumes pure, terminating callbacks. It still relies on recognized
operations.

## Finishing one specialization at a time

The compiler registers a specialization before checking its body. This
gives recursive calls a function number. A single table indexed by
specialization records whether to pass a record's fields separately and
how to return the result.
An ordinary scalar function needs no entry. A known empty input still
evaluates its producer and skips the loop.

Each finished function goes into shared arrays, and the next one reuses the SSA
buffers.
The emitter patches local branches immediately. Calls and references to
literal data wait until the emitter finishes the image. The output file
is created only after the whole check succeeds.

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
string, a list, a tuple, a record or another data type.

Two types can have a constructor with the same name. The methods of each type
use its own, and other code writes `Store.Failed(n)`.

A type can have parameters, such as `Tree(a) : [Empty, Node(Tree(a), a,
Tree(a))]`. A program that uses `Tree(Nat)` and `Tree(Str)` gets a separate copy
of each function for each of them. The items of an empty tree can be unknown at
first, as in `xs.fold(Empty, |tree, x| tree.insert(x))`. The checker then finds
their type from a later `insert`, or from the signature of a function that takes
the tree.

If every value of a type fits in 62 bits, as in `[Red, Black]` or
`[Free, Set(Bool), At(U32)]`, a value is a [plain number](src/front/records.rs).
The constructor index has the highest bits and the last field the lowest. Such a
type can be a field of another one. It needs no pointer in a list, a record or a
result, and a list gives each item one, two, four or eight bytes. The numbers
have the order of the values, so sorting, `==` and `<` work on them directly,
unless a type in it has its own `compare` or `equals`. The checker still tells the
types apart. The builder replaces them with integer types once it finishes a
function. A type with parameters stays a record.

A constructor of any other type is a record with the constructor index first,
unless its type has no other constructor. The index is part of the header in
memory. A constructor without fields is a literal in the executable. A record has
at most 63 words with its bitmap. A constructor with more than 60 fields puts the
remaining fields in a record in the last slot.

[Clauses and arms](src/front/cases.rs) run from top to bottom. When a
check fails, control goes to the next clause. Later clauses use the fields that
an earlier one has already read. The checker rejects a clause that can't match
and a match that misses a case. It leaves out the checks of the last clause,
because every other value has matched by then.

A pattern such as `'0'..'9'` tests a byte or another word with one comparison. The
program subtracts the lower end and compares what is left with the size of the range. A
byte below it wraps to a large word.

In `Node(1, t, t)` both fields own a reference to the same tree. When the
node dies, the runtime drops both references. An empty constructor can
appear in any number of nodes because its literal lives until exit.

[update.fn](tests/programs/data/update.fn) copies one root-to-leaf path while retaining
the old tree. It sums both versions. [irregular.fn](tests/programs/data/irregular.fn)
combines two different traversals of an uneven tree.

### Tuples and results as one value

A tuple is a record, like the only constructor of a type. The [front
end](src/front/boxed.rs) also remembers the members of each tuple that a
function makes, and uses them wherever the function takes the tuple apart. If
nothing else reads the record, the program never makes it.

A call passes and returns a tuple of two or three members in registers if the
signature has the tuple. It passes one record if a type variable stands for the
tuple, as in `id : a -> a`.

A `Result` is its value, or a negative number for the error. If the error carries
a value, the result is a tuple of two such results. The value goes into a record
if -1 could be one of its values, as in `Result(Int, [Missing])`. A list stores
each `Result` in a record too, as if it were the only member of a tuple.

### Comparing and hashing

`x == y`, `x < y` and `x.hash_into(hasher)` work on numbers, strings, lists,
tuples, records and data types. The compiler [writes these
functions](src/front/derive.rs) for each type that a program compares, unless
the type supplies its own implementation. A declared type needs a
`compare` signature to derive an order. An anonymous record has no order.

For `Point : {x: Nat, y: Nat}`, the parameter of `x_of(p) -> p.x` takes a
record. In the block of `Point` the same field read asks for a `Point`.
A signature can say which one to take in either place. See
[nominal.fn](tests/programs/data/nominal.fn).

`"${x}"` and `x.inspect()` show the same types in the form of their source, in
[functions](src/front/inspect.rs) that the compiler also writes.

### Functions of a type variable

In `f : Nat -> a where a.of : Nat -> a`, the body of `f` can call `a.of(n)`. Each
instance has a local `a` that holds the type and takes no space at run time. If
only the result has the variable, each call gets its own instance, which the
compiler checks after the caller has decided the type.

### Library types

`Map`, `Set` and `SortedMap` are ordinary Faun code. The build script
[packs](build/packed.rs) their modules into the compiler without comments and
tests. It checks the syntax of the packed text and keeps its tokens.
Unused library functions need no further syntax check.

The build script gives each packed module one bit in a 64-bit word.
For example, the entry for `Set` has bits for `Set`, `Map` and `Mixer`.
Reading that name selects all three modules in dependency order.
The compiler checks them like the program's own files.

It reads only the definitions that the program [can reach](src/reach.rs). The build
script [notes](build/parts.rs) what each function and type names. A type name in the
program reaches the type, and a name after a dot reaches the methods with that
name, but only those of types that something reaches. An import reaches a
function. The methods that operators, interpolation and `Map` keys call always
come with their type, because no name in the program leads to them.

A module that the prelude doesn't have, such as the one with `Reverse`, is
packed too. Only the files that import its names can use them.

Four packed modules supply the private helpers of `F64`. Decimal text,
bit patterns, rounding and fused multiply-add share the binary64 format.
Sine and cosine share their tables, as do the exponential and hyperbolic
tangent. The logarithm has its own tables. The first call that needs a
module adds its functions and types to the file list. Declared types count
up and generic applications count down, so adding a module leaves earlier
types in place.

A decimal literal can also supply an `F32`. When the file uses that type,
the checker keeps a second rounding of the original decimal. Rounding
an already rounded `F64` can give the wrong answer near a halfway point.
The [test](tests/programs/numbers/single.fn) adds zero to a number just
above one such point. The private `F32` exponential and logarithm helpers
load after the module that declares `F32`, so their signatures can use it.

Sorting by numbers calls a routine of the runtime. Any other key goes through
[sort.fn](library/sort.fn), which uses the library's merge sort.

An insert changes the lists of a `Map` in place unless [another value
shares them](#who-can-update-a-list).

## Inferring signatures

The checker often needs the type of a call before it reads the body for
that caller. [Inference](src/infer.rs) gives a definition a type with
variables and a set of requirements. Together these form its *scheme*.
A written signature constrains the scheme. Inference reads the functions
that lack a signature or have a hole such as `Result(Str, _)`, what they call,
and the callers that can decide a part of their types.

[Specialization](src/index/signature/inferred.rs) gets the parts of the scheme
that determine the layout of a call. Both written and inferred types use the
same slots for parameters, results and type variables. A literal that depends
on a type variable refers to its slot. Filling the result in
`f : {x: Nat, *} -> _` keeps the requirement on `x`, even if the body ignores it.
The compiler only formats inferred types for diagnostics.

An `expect` is a caller too. Inference checks each one as a pure body that must
return `Bool`, even when there is no call from `main!`. The index checks the
names and arities of types in declarations before any specialization.

Inference gives each expression a type with variables and unifies them. A
function can have more than one type, so each call gets a copy of its variables.
What a method, a field or a copy of a record needs is kept as a constraint until
the type is known. The levels of the variables say which a body can generalize.
A parameter can turn out to be a callback. Storing it in a data structure or
returning it restricts it to a value, even if a later call decides its type.

In `pair(x) -> (x.empty(), x.empty())`, the type of `x` must supply
`empty`. If the receiver is still a variable when the checker finishes
the definition, it unifies the types of all calls of that method on that
type. The [function](tests/programs/inference/method_receivers.fn) has
type `a -> (b, b) where a.empty : a -> b`. It returns two numbers for
`Count` and two strings for `Label`. Mutually recursive functions share
their requirements until the checker has read the whole group.

When the receiver is known, each call gets its own copy of the method's
type. The type [`Source`](tests/programs/inference/method_results.fn)
supplies `empty : Source -> List(a)`. One call can return a list of numbers
and the other a list of booleans. The receiver can become known even
after the first call. Writing [`Source.empty(x)`](tests/programs/inference/qualified_calls.fn)
anywhere in the body tells the checker that `x` is a `Source`.
Likewise, `List.map(xs, f)` says that `xs` is a list.

A method requirement can outlive the definition only if a caller can
decide the receiver. For example, `ready(_) -> [].sort()` lets callers
decide which elements to compare through the type of its result.
In `size(_) -> [].sort().size()` the item type appears nowhere in the
arguments or result. Nothing can supply `compare`, so even an unused
definition is an error. A variable can also reach the caller through
the arguments or result of another required method.

In [a chain of powers](tests/programs/inference/signed_powers.fn), each
exponent is a `Nat` and each result has the type of the base. A final
`.neg()` can make the first numeral an `Int`. All the bases and results
share one type variable. The stock checker stops looking back after eight
calls. [The refusal tests](cli/tests/refused.rs) check longer chains in
tiny and verify that a base fixed at `Nat` still rules out `.neg()`.

Each `*` in a signature stands for a separate set of fields or tags chosen by
the caller. Inside the body, the sets are distinct and cannot acquire fields
from a use. A call gets fresh variables for them. Its result can join a
branch that returns more tags. A test against the result must use a tag
the call can already return.
With or without a signature, a caller can supply more tags if the result
shares the rest of its row with a parameter or a required method.

A `where` clause gives the body assumptions about methods. Two assumptions
about the same method must agree, including those from different aliases.
A comparison of tuples asks for the method on their elements. A named type
has to supply its own method. When the compiler supplies the body, inference
checks the fields with the assumptions from the method signature.

The types of the callers then go back to the function. In `add(x) -> x + 1`, `x`
can be any number. If every call passes a `U8`, the signature is `U8 -> U8`. If
nothing decides the number, it is a `Nat`. A variable for which callers have
different types stays a variable in the signature. An effect can also have
an inferred signature. If it only calls itself and nothing supplies a value
of its result type, it returns `[]`.

Some layouts still depend on the caller. For example, the type of an open
record can determine which other fields a copy keeps. The checker can find
the result by specializing the body. Inference keeps the result of checking
the body separately from the layout. If no call reaches the body,
the checker can report an error found while settling its constraints without
running inference again.

The checker reports errors in a function as it generates code. It can't do this
for a function whose signature has type
variables or callbacks, because those depend on the caller. Inference reads these
functions and reports their errors, even in a program with every signature.

The checker uses one copy of a function for all calls whose arguments have the same
types. A literal such as `100` has no type yet, so `low(g(100))` and `g(100) * 5`
share a copy of `g`, although the first needs a `U8` and the second a `Nat`. When
calls share a number and it isn't a `Nat` in the end, the checker starts again.
Inference then also gives the types of numbers in arguments, list items and
return values. A call whose number still has no type gets its own copy.

For a record with such a number, inference gives the layout at the call
that needs it. In [record_calls_reverse.fn](tests/programs/inference/record_calls_reverse.fn),
both calls return a record with fields `count` and `delta`. Only the second
caller passes the record to `delta_of`, which takes a `Shape`. Its `delta`
is an `Int`, so subtracting 64 from 15 gives −49. The first call leaves
`delta` a `Nat`, so the same subtraction gives zero.

For `Result(a, e)`, each call decides whether `e` is a set of names, which fits in
the word of the result, or a value, which needs a second word.

## Checking signatures and scheduling work

A signature immediately before a definition can specify concrete inputs,
a result and pure callback types. See [typed.fn](tests/programs/literals/typed.fn). The
supported types include `Bool`, `Nat`, `Int`, `U8`, `U16`, `U32`, `U64`,
`F32`, `F64`, `Str`, lists, records and the program's data types. The index checks
that an effect such as `send!` has a `=>` arrow and that each clause names
its effect parameters with `!`. Specialization supports only a subset of
effects. A call that passes a callback on to another effect can still
leave its arrow unchecked.

[Inference](#inferring-signatures) checks a function with type variables or
callbacks in its signature before it has a caller. Specialization checks the
others. Consider `first : (a, b) -> a`. Returning the second argument is an error
even if every call passes two numbers, or if there are no calls. The variables of
`first` stay distinct. A call to `same : a -> a` inside `first` gets its own
bindings, so `same(y)` still has type `b`.

Specialization reuses a buffer for the types that a call gives to the variables.
A callback can start another specialization while the enclosing function still
needs its bindings. A value of type `Box(Nat)` already gives the argument to match
against `a` in `Box(a)`. The checker reads it from the box's type.

Inference reads the requirements of a type variable from `where`, with local
aliases and [the prelude](../library/bounds.fn). An operation that the `where`
leaves out is an error. Once a caller chooses a type, the compiler checks that its
required members exist and take the right number of arguments. It does not compare
complete member signatures.

For a single member in a `where`, the checker can detect a method that
requires itself with an argument wrapped in another layer of its type.
It can also tell when neither the caller nor the library fixes the result
of a bound. In `r.fold : (r, c, (c, Nat) -> c) -> c`, the state `c` occurs
in the same places as the state of `List.fold`. A call with `r = List(Nat)`
alone leaves `c` unknown. The catalogue records these places for short
signatures. Longer ones and bounds that depend on each other can still
leave an unknown type unchecked.

In an unused body the index can still rule out a negative literal expression
as the receiver of a method that requires a natural number.

A pattern in `if xs is [x, *] then x else fallback` binds `x` in the
first branch. For `p & q`, names from a successful `p` are available in
`q`. For `p | q`, only names that both sides bind are available on success.
An unresolved name can still come from a later batch or an import. The
index checks these names when it links the files.

This is a partial check. Method calls and definitions in imports or later
batches can have unknown results. Packed library bodies omit constraints. These
cases still rely on checking concrete uses.

The checker assigns a function number and uses a concrete declared
result directly. Other results start with a fresh type variable. The
checker binds data arguments before checking callback signatures, so
a later argument can determine an earlier callback's input. Direct
checking normally queues new instances. Pattern clauses and library
definitions can demand a result immediately. A base clause can determine
the slots of a recursive pair return.

In `counts.update_or(key, 0, .add(1))`, the enclosing function can still
decide the width of the counter. When the result type has an undecided
argument, the compiler can wait to check the callback. Recursive calls
can still use the same specialization while it waits.

A use that needs a concrete representation can suspend its caller and
check the callee immediately. Examples include calling a method on an
inferred list and passing a call result to a specialization.
