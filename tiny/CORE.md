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

Building tiny-core needs clang for the runtimes. The compiler writes the executable directly.
If the output already exists, it writes a new file and renames it, so that an
older program can keep running.

[The README](README.md) describes the crates and how to add a target.

## Parsing on demand

`build` reads one main file and the sibling files that it imports. It checks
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
A record carries a bitmap of pointer fields and the update pass tracks
which calls can return an alias of their input.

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
For doubles, `compare_f64` in [host.s](targets/x86-64/runtime/host.s) orders negative
zero below positive zero and treats all NaNs as one value above infinity.
Branches and comparisons that produce a Boolean use the same flags.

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
include values around 2^61 and up to 10^25. About 10% of the programs use
something that tiny-core rejects.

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
no expression IR between the checker and SSA. Storing the shape of each
expression didn't make builds faster than reading the tokens again. A failed
check ends the build after syntax diagnostics.

As an independent check, [the token mutation test](src/oracle.rs) compares the
on-demand parser with the full one, including edits to unused code. The
[test programs](tests/programs) have expected results that stock Faun wrote.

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

Values, blocks and functions have separate 32-bit [index types](src/ssa.rs).
The entry block's parameters are the function's, and a jump passes a value
for each parameter of its target. A [builder](src/builder.rs) emits
the instructions and closes the blocks. It also holds the types that are
still undecided and the edits for reference counts. The back end reads
only the finished function. A function that has to wait for [what its callees
take](#marking-shared-values) keeps a copy of its code until then.

Each SSA instruction occupies 16 bytes, or 24 with its result number.
Calls, constructors, jumps and returns refer to a run of the function's
operand array by its start and length. Calls to runtime routines have
their own instruction. Numeric literals for lists live together in a separate
array. Nested calls push their inputs onto one scratch stack. Up to four
logical argument types fit in a local array. Wider calls borrow a reusable
vector. Each 32-byte block holds a range in the function's instruction
array. Ownership analysis records where to insert retains and releases,
then appends the revised blocks and redirects their ranges. A backwards scan
sets the copy flag on each list update. The next function reuses
the buffers. The emitter keeps literal bytes together. Each unresolved
call stores its target in the displacement field, so only a four-byte
patch position needs to live outside the image.

### Supported programs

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
parameters, and use the library's [`Map`, `Set` and `SortedMap`](#library-types).
General packages, effects and escaping lambdas still require the stock compiler.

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
A cold compile fills that slot on the first ordinary call and appends a
reference to the same file list used for program sources. It reads no
library files and writes no cache.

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
tokens. The [matcher](src/shape.rs) lets each clause use its own
parameter names. The recursive call must name the same function and
use each binding in the position the rule specifies.

A match puts an operation in a spare byte of the definition. A further
clause clears it. An unused definition can get a tag, but it gets no
SSA or native code. Every call reads the same tag. The checker compares
generic variables before specialization can give them the same machine
type. It accepts an omitted signature. More specific signatures and
different bodies take the ordinary call path. The
[traversal tests](cli/tests/support/traversals.rs) compare whole executables and
check changed definitions against results from stock.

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

The general clause path supports empty, singleton, head and suffix
list patterns, wildcards, Boolean tags, zero and successor. A nonzero
integer literal needs an irrefutable fallback. It tracks coverage for up to six
argument positions. List patterns can project several arguments after
testing their lengths. Constructing a nonempty list copies words. Taking a
tail copies them only if [something else needs the
list](#dropping-the-start-of-a-list).

In `total([x, *rest], n) -> total(rest, n + x)` the tail only goes back to
`total` in the same argument. The [builder](src/builder/walk.rs) then moves the
body to a second function that also takes the position where the list starts.
It reads `x` at that position and passes the position plus one with the same
list. `total` calls this function with zero, so its callers don't change. The
builder does this on the finished SSA, so the syntax of the pattern makes no
difference. `xs.drop(k)` works like a tail too. The recursive call doesn't have
to come last, and several lists can have a position each. The body can also
read the length or the items of the tail. If it needs the tail or the whole
list in another way, as in `rest.append(x)`, it drops the items before the
position. A walk doesn't change its list in place. A list that a loop inside
the function needs whole doesn't get a position, and neither does a pattern
such as `[a, *middle, b]`.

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
write a list of bytes to standard output.

Shortest Path reads a list of bytes with `host.run_stdin!`. Run Length,
Edit Distance and Sudoku use `host.stdin.map_lines!`. Both paths use an
8 KiB buffer. The line reader strips LF or CRLF, validates UTF-8 and
accepts a final unterminated line. Each line's temporary allocations
can be reclaimed after writing the result. Output errors terminate the
process. `host.stdin.read_lines!`, `read_text!`, `read!` and `fold_lines!`
return a `Result`, so a program can handle a failed read.

A string uses the same storage as its UTF-8 byte list. Converting it to
bytes preserves any aliases. Splitting a string produces a list of strings.
The checker can bind a fixed number of elements in an `is` expression
with a fallback arm. A `Result` can
carry a natural number, a word list or a record in one register. A pair
can use two registers when its first component is a pointer. An error
sets every bit of the first register. In SSA the error has type `FAILED`,
which fits any result even before the checker knows the payload type.

No value stores the name of its error or the error's fields. A pattern can
name an error only if every type that has it has no other error.
The checker also rejects derived comparisons and hashing of results when a
source file declares several errors together or an error with fields. The
layout loses the information needed to distinguish two such failures.
The checker can still accept an error with a field of the wrong type or
a tag that another signature declares. It checks the name and number of
fields without tracking the set of errors for each result.

Clauses with ranges, strings, several list elements or alternatives use the
[general matcher](src/front/cases.rs), which also checks that they cover every
value. [Simpler clauses](src/front/patterns.rs) compile directly to branches.

### Arrays and fold state

A range travels as its exclusive bound through inferred calls. A concrete
list parameter can require materializing the elements. Other numeric
lists use a length and one [item](#item-sizes) per element. The checker builds
loops for `map`, `map2`, `keep_if`, `keep_while`, `fold`, `fold_right`,
`running_fold`, `flat_map`, `map_with_state`, `count`, `find_index`, `any`,
`all`, `try_fold` and `times`. A fold over zipped lists stops at the shorter
length. A fallible fold stops on the first error. A lambda in a traversal
can use loop parameters directly. A named helper gets its own body.
Maps and filters can share a loop with each other and a final sum.
A `get`, `first` or `last` followed
by `ok_or` selects the fallback when the index is outside the list.

Local pairs and tuples name consecutive entries in a [field
buffer](src/front/pairs.rs). Each entry gives an SSA value and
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
For `{ticks: .add(1), *m}`, the checker looks ahead for the `*` and reads
`m` once. It groups paths by their first field, so `a.b` and `a.c` build
one new `a`. Updating both `a` and `a.b` is an error in either order.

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

A signature can carry a record of up to three scalar fields across a
call. The [checker](src/front/records.rs) decides this once per
specialization, before reading the body. All arguments and the result
must be scalars or such records. A lookup in a list can return a pointer
that the caller stores again. Splitting that result would allocate a
copy on every move through a heap.

For a simple clause each incoming field is an entry parameter. The
builder groups those parameters just like the fields of a literal.
Calls returning a record do the same with up to three results. [Rotating a triple](tests/programs/records/rotate_fields.fn)
can therefore pass through a recursive call without an allocation.
Pattern dispatch still takes the original arguments. Constants keep
their single global slot.

When both arms of a branch construct a record of scalars, the joining
block takes a parameter only for fields with different value numbers.
For `if flag then {x: p.y, *p} else p`, the result can still use `p.y`
directly. When every field changes, the operands of each constructor
double as jump arguments.

A lambda in `fold`, `fold_right` or `times` can carry the same fields
around the loop using the tuple machinery. This works for a
local constructor. It also works for an incoming pointer when the first
lambda parameter unpacks the state, as in `.fold(totals, |{count, sum}, x| ...)`.
Otherwise an existing pointer stays intact, since splitting it can force
another allocation on every step. Records with lists or other records
still cross branches and loop edges by pointer.

A list of records stores one pointer per element. Numeric, Boolean and
record lists nest up to four levels. Each level has the same sequence
of type tags, so adding or removing one level takes a fixed offset.
Boolean lists use one byte per element and share the ordinary list operations.
The checker stores a list's known length and any constraint on its leaf
type together, keyed by SSA value. A record needs per-field constraints
only while its types are open.

Sorting by integers uses stable bytewise passes over indices. If a key is
outside `-2^61..2^61`, it merges sorted runs of indices instead. Merging works
for every key but takes much longer when they are all words.

### Who can update a list

Dijkstra keeps its distances and heap in a record. A step can replace one
entry in each list. Copying both lists at every step makes the cost of
one update depend on the size of the graph.

An append, swap or replacement takes the original list. A [backwards
walk](src/share.rs) over the finished function decides who can change
it. It follows a record's fields separately, so a later read of
the heap needn't keep an old copy of the distances alive.

In `if x == 0 then ys else ys.set(0, x)`, each arm gives its list to
the join. A jump takes its arguments just as a record constructor takes
its fields. If an arm keeps another use of the list, it marks the list
shared. The join owns its parameter. A function that only reads values
can borrow them through jumps. For example, `xs.get(i).ok_or([]).size()`
can return the length without marking the chosen item. A loop owns its
state and borrows its captures for the entire body.

In `rows.update(i, .append(x))`, the update replaces the row it read at
`i`. When the table and row are private, both can change in place.
The same rules apply to a chain of updates inside a fold. The loop
[reclaims allocations](#reclaiming-loop-allocations) as it would for
any nested list.

### Marking shared values

`graph.update_or(node, [], .append(edge))` changes one list inside a `Map`.
The map can give the list away when this is the last use of the old map.
Another owner may still reach the same list through a copy of the map.

Each list, record and cell has a bit that says whether it's shared. It's clear
in a new value. When a program stores a value that it also uses later, the
backwards walk adds an instruction to set the bit there.

`append`, `set` and `swap` take the original list. The low bit of the
last argument forces a copy if the program still needs the list. Otherwise
the operation only copies a shared list. The rest of that word tells the
runtime where to mark each item that both lists will contain. An append
that needs a copy allocates room for the new item at the same time.
A prefix or concatenation can also reuse a private list when its items
need no marks.

Reading `r.items` from a shared `r` gives a shared list. The generated code
only tests this where the program changes the list or gives it away. To know
what is still in use, the pass follows each value back to the parameter, field
and item that it came from. An update that replaces the item it has just read
moves that item without marking it.

For `solver.clauses[i]`, the builder saves the instruction numbers of
the field read and the item read. The same index lists calls, globals
and literals that can affect sharing. Once the pass knows the callees,
it keeps only reads with a parent, ordered by value number. The pass
looks up pointer layouts as needed. Four bits per value say whether
it's a literal, reads from a parent, comes from outside the function
or has moved. For each group of 64 values the pass knows where its
reads end. Counting the remaining read bits locates a value's parent
in the index.

When a value changes hands, the walk follows its reads back to their
root. It keeps live values in order by root, then by value number.
Giving away `solver` only needs to check the entries for `solver`. If
the program keeps `solver.clauses`, the walk marks that field shared.
Two paths can overlap if one is a prefix of the other. Different fields
separate two paths, but two list indices might be equal.

At the start of a block the walk drops every root from the first
parameter onwards, along with all its fields. Repeated uses of a record
field can share one SSA value when the builder finds the same read in
the last 16 instructions of the current block.

A function can take a parameter or only read it. The pass decides this for a
function after the functions that it calls. In a cycle, it assumes that one of
them takes every parameter. A program that [counts
references](#counting-references) keeps its copies.

In `next = {clauses, *solver}` the list can belong to `next` even when one arm
of a later branch uses `clauses`. The [builder](src/builder.rs) reads
`next.clauses` in its place. It stops at any jump that could have skipped
the constructor. It reserves a value number for each pointer field and
inserts the reads that have a use when it inserts the constructor.

### Reclaiming loop allocations

For an array or record accumulator the compiler saves the allocation
list before entering the loop. The next state keeps reachable records
and arrays alive. Four bits per field describe the number of list
layers and whether they end in records. The runtime follows these
pointers and marks their links before walking back to the checkpoint.

If the accumulator contains a list of lists or records, tracing it can take
longer than the step itself. The loop then waits until it has allocated as much
as the accumulator contained the last time, plus 4 KiB. The time to trace is
then proportional to what the loop allocates. An `each!` loop that only
prints can reclaim temporary storage after each iteration.

Records and arrays of up to 125 words share 4 KiB pages by size and
reuse free slots. Short arrays round up to a power of two including the
header. Larger arrays use separate mappings and can reuse one of the
same size. The [collector](#collecting-garbage) frees what loops leave
behind.

### Item sizes

A `Bool`, a `U8` and a byte of a string take one byte in a list. A `U16` takes
two, a `U32` four, and any other item takes a word. The size comes from the
[representation](src/ssa.rs) of the list, so the runtime has one routine for
each list operation. The compiler passes the item size as its last argument.

A later use can decide what `[1, 2, 3]` holds. Until then its value has a type
variable for the items, which `list_layout` makes and every list made from it
shares. The builder reads the sizes from these variables when it finishes the
function. A list that goes to or from another function has to have a size by
then, so its numerals become `Nat` if nothing has decided them. A constant that
only lists numbers has no size of its own. Each use makes the literal again.

Every allocation keeps its size next to its length. When that many words
wouldn't fit, the items are smaller than a word and can't be pointers, so the
collector skips them.

### Dropping the start of a list

In `f([x, *rest]) -> g(rest.append(x))` nothing else needs the list, so `rest`
keeps its items where they are. The runtime writes a new header over the
dropped items. It holds the length and the address of the allocation, which the
collector, a checkpoint and `append` use. A program can then parse a text by
passing the rest from function to function, or use a list as a queue.

The header has three words, so dropping fewer items from an allocation copies
the rest once and leaves room for a header. A shared list is copied too. The
allocation stays in use for as long as the rest of its list. Constants drop
items by copying, because freezing them marks only whole allocations.
Programs that count references also copy, since they skip the sharing pass.

### Numbers and reference counts

Reference-counted cells and large integers share a [word
arena](targets/x86-64/runtime/heap.s). When it fills, the allocator maps at least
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
[big.s](targets/x86-64/runtime/big.s). The emitter omits the test when the operands are
known to be small, such as a list length plus one. It also omits the test on
a sum that is only used as a list index, as in `xs.get(k * n + j)`, because
an index out of range is past the end of the list.

The program reclaims large numbers only when it exits. A loop that
computes many of them can use a lot of memory.

`Int`, `Nat` and each machine word are separate types, also inside lists and
records. `2 - 5` is 0 for a `Nat` and -3 for an `Int`. The type of a numeral
can be decided by a later callee. In [late_integer.fn](tests/programs/basics/late_integer.fn),
`signed` makes an earlier subtraction signed. For arithmetic in ordinary
functions the checker waits for the queue to empty before defaulting to
`Nat`. Constant initializers settle their dependencies immediately.
With `Shape = {count: Nat, delta: Int}` declared, the record
`{count: 0, delta: 0}` only becomes a `Shape` when it is used as one.

Some programs that stock Faun accepts don't compile. A function without a
signature can't take the same numerals as both `Nat` and `Int`. A record
of numerals can need a declared type when it is passed to such a function.
A list of numerals that goes to or from such a function becomes a `List(Nat)`,
unless something has already decided its items. The program doesn't compile if
only the function's body, or only what uses its result, needs a `List(U8)`.

For a pure unsigned recurrence whose step combines earlier values with
wrapping arithmetic, the emitter can keep a bounded window of results
in registers. Other functions use the ordinary call sequence.

The [emitter](targets/x86-64/src/emit.rs) walks each function once, from its last
instruction to its first, and writes machine code from the end of the
image towards the start. A forward jump therefore knows its distance and
can be short. Only jumps back and calls to unfinished functions need
patching.

The same walk [assigns registers](targets/x86-64/src/emit/homes.rs). The first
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

Faun calls pass the first six words in registers. The SSA type picks
a general register or an XMM register for each argument position. A
pair of three-dimensional vectors fits in `xmm2` through `xmm7`.
Runtime calls keep their general registers. Results use `rax`, `r14`
and `xmm0` in order. The caller saves live registers across the call.
A tail jump, including a jump to the same function, shuffles arguments
into their ordinary incoming locations and discards the current frame.

### The arm64 target

The [emitter for arm64](targets/aarch64/src/emit.rs) works the same way, with 24
registers for values. Results use `x0`, `x17` and `d0`, and none of these holds a
value between instructions. A call changes the link register, so the caller
saves it with its live registers, unless the function has a frame.

The [runtime](targets/aarch64/runtime/runtime.h) is C. Its routines take the heap
first and then their arguments, and the emitter passes values in the same
registers. A routine that programs call often, such as the one for records, keeps
more registers than other C functions. Compiled code takes a free cell itself.

The build script compiles the runtime once for each system. It checks that all of
the runtime is in one section without relocations, and the emitter then copies
those bytes into the executable.

macOS only runs signed programs that `dyld` loads. The
[emitter signs them itself](targets/aarch64/src/macho.rs). They don't call libSystem
and make their own system calls. The main thread's stack can't grow on macOS, so a
program starts by moving to one that it has reserved.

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
the block, accumulator and storage that a step can reclaim.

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
Only unresolved argument types, including either member of a pair,
trigger the guard against an unbounded cycle of new specializations.
All loaded files have their imports and exports checked. Use explicit
sibling imports such as `import ops {apply}` or `import ops {apply: run}`. `import faun {Reverse}`
and `import faun.combinatorics {product2}` import from the [packed
library](#library-types).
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

## Finishing one specialization at a time

In [fixed.fn](tests/programs/literals/fixed.fn), the imported function `fixed` returns
three elements on either branch. Another import, `forward`, returns its
argument. The caller can use 3 as a loop bound even after the checker has
emitted both functions.

The compiler registers a specialization before checking its body. This
gives recursive calls a function number. A single table indexed by
specialization records whether to pass a record's fields separately and
how to return the result.
An ordinary scalar function needs no entry. A pair result records both
field types and a wider tuple records its array type and width. A list
result can record its length once the body checks. This can be a constant or
the length of a particular parameter. Callers substitute their own argument
for that parameter when the checker emits the call, because following calls
back at every use of a length is slow. If two branches disagree or a
recursive call has no summary yet, the caller reads the length at runtime. A
known empty input still evaluates its producer and skips the loop.

After emission the next function can reuse the SSA buffers.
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
string, a list, a tuple, a record or another data type.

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

[Clauses and arms](src/front/cases.rs) run from top to bottom. When a
check fails, control goes to the next clause. Later clauses use the fields that
an earlier one has already read. The checker rejects a clause that can't match
and a match that misses a case. It leaves out the checks of the last clause,
because every other value has matched by then.

### Collecting garbage

A program that has allocated enough since the last collection frees the
allocations that nothing can reach. [The collector](targets/x86-64/runtime/collect.s) treats
every word on the stack, in a register and in a constant's lists as a possible
pointer. It then follows the words in each allocation that it finds. It never moves an
allocation, so generated code doesn't have to describe its frames.

Cells of one size share chunks of 64 KiB. A table outside the chunks marks the
cells in use, so a cell has no header. Allocating takes the next cell from a
run of free ones. After a collection the allocator looks for runs in the old
chunks before it takes a new one. A chunk without any used cells can switch to
another size.

The heap can grow to 2 MiB plus twice what is in use before the next
collection. A list that a loop frees doesn't count. If a loop's accumulator can
contain cells, the loop leaves all of its garbage to the collector. A loop
that [traces its own state](#reclaiming-loop-allocations) can leave garbage
after its last trace. The first such loop can run without starting the
collector. The next one enables collection so that repeated loops don't
accumulate those leftovers. This never switches off an active collector.

Set `TINY_STRESS=1` when building `tiny-core` to collect at every small
allocation. A pointer that the collector can't find then fails in the first
test that uses it.

### Counting references

A file whose only data type has one empty constructor and one with one to three
integer or recursive fields counts references instead. If a program then uses
the type in another way, such as in a nested pattern, the compiler starts again
and uses cells.

[update.fn](tests/programs/data/update.fn) copies one root-to-leaf path while retaining
the old tree. It sums both versions. [irregular.fn](tests/programs/data/irregular.fn)
combines two different traversals of an uneven tree.

An empty value is zero. Nonempty values use 32-byte cells with their
own free list. Each cell stores a reference count and a child bitmap.
Once every type in a function is known, [a backward walk](src/builder/owned.rs)
over its SSA blocks counts references to the recursive values. In
`Node(1, t, t)` the walk adds a retain for the first `t` and the second
takes the reference. If only one arm of an `if` reads `t`, the other
releases it. A list callback that reads `t` retains it on each step, and the
loop's exit releases it. Opening a unique cell transfers its children.
Opening a shared one retains them.
The free list recycles cells until exit. The runtime traps on an invalid
count or a nonzero live cell count at exit.

### Tuples and results as one value

A tuple in a local variable or a call has a register for each member. A list,
a field or a type variable needs one word, so `[("a", 1), ("b", 2)]` stores each
tuple in a cell, like a constructor with two fields. The
[front end](src/front/boxed.rs) makes the cell when a tuple goes into the list
and reads the members when it comes out.

A `Result` is its value, or -1 for the error. The value goes into a cell if -1
could be one of its values, as in `Result(Int, [Missing])`. A list stores each
`Result` in a cell too, as if it were the only member of a tuple.

### Comparing and hashing

`x == y`, `x < y` and `x.hash_into(hasher)` work on numbers, strings, lists,
tuples, records and data types. The compiler [writes these
functions](src/front/derive.rs) for each type that a program compares, unless
the type declares its own.

### Library types

`Map`, `Set` and `SortedMap` are ordinary Faun code. The build script
[packs](build/packed.rs) their modules into the compiler without comments and
tests. It keeps the tokens it already read to find module dependencies.
A program that names one of these types compiles its module, and those
that the module uses, like the program's own files.

A module that the prelude doesn't have, such as the one with `Reverse`, is
packed too. Only the files that import its names can use them.

Sorting by numbers calls a routine of the runtime. Any other key goes through
[sort.fn](library/sort.fn), which uses the library's merge sort.

An insert changes the lists of a `Map` in place unless [another value
shares them](#marking-shared-values).

## Checking signatures and scheduling work

A signature immediately before a definition can specify concrete inputs,
a result and pure callback types. See [typed.fn](tests/programs/literals/typed.fn). The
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
