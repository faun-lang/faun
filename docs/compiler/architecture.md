# Architecture

This note owns the shape of the compiler: the tiers a program passes
through, and what each tier decides and leaves to the next. How values are
counted and reused in memory is in [memory](memory.md).

## The tiers

```text
source      → frontend   names, types, coverage, specialization, resources
            → Barb       first-order values; optimization and recognition
            → machine IR representation, ownership, structured control
            → target     registers, calling convention, encoding, image
```

**The frontend** finds every error a programmer can
cause, desugars all syntax into calls, constructors and matches, and
passes Barb a typed, monomorphized, first-order program. A library stops
before Barb.

**Barb** is a first-order language in A-normal form (ANF), where every
argument is a local and anything else is bound first. An expression is one
of five forms: a local, a constructor, a literal, a call of a named
definition, or a match. A type is a name with constructors. `if` is a match on `Bool`, records and
tuples are one-constructor types, and numbers are recursion over
constructors. A definition with no body is one the target computes, an
effect among them. [Barb](barb.md) has the reasons for its shape.

**Machine IR** decides how each value is stored: as
a word, a number known to fit some width, an arbitrary-precision natural, a
counted cell, or a sequence buffer. It places reference counts, lays out
data, and keeps control structured: regions take parameters, and a loop
stays the tail call it was written as.

**A target** fits the program to its word and its call
budget, legalizes it so that every count, allocation and buffer becomes
loads, stores and calls to routines written in machine IR, and emits an
image. The targets are x86-64 Linux and Windows, wasm32 WASI, the 6502
under sim65 and as an NES cartridge, AArch64 macOS, and an Armv6-M board.

The crates follow the tiers. Each depends only on the tiers above it, the
driver that runs the line depends on no target, and the command chooses
the target. Barb is a crate of its own so that its interface is only what
is `pub`, and a change below Barb rebuilds neither it nor the frontend.

## Where a pass belongs

Write down the facts needed to prove the rewrite safe, then the facts
needed to decide whether it pays. Put each decision at the first tier
that has those facts.

| Facts the decision needs                                                                    | Owner      | Example                                                                                  |
| ------------------------------------------------------------------------------------------- | ---------- | ---------------------------------------------------------------------------------------- |
| Constructors, recursion, evaluation order, purity, readers, lengths                         | Barb       | Feed a producer directly to its sole consumer                                            |
| Concrete layouts, overlapping views, buffer offsets, capacity, claims, last uses of storage | Machine IR | Decide whether an append can reuse the allocation                                        |
| Calling convention, available registers, instruction costs                                  | Target     | Fit a loop's arguments to the call budget, or return a wide record in the caller's frame |

A single reader of a list does not prove exclusive ownership of the
buffer behind it. Barb can eliminate the list while machine IR still
has to protect aliases of the elements. Conversely, if an optimization
needs to recognize a fold from loads and branches, check whether Barb
already had the equation before lowering.

When the decisions span tiers, express the logical operation or record
its proof in Barb. Lower it once, choosing storage where the layout is
known. Pass a target limit to the decision that needs it. Keep proofs
tied to the program that established them and recompute them after a
rewrite. If a later Barb pass exposes another instance of an existing
rule, reuse that rule at a named point in the schedule.

Test the decision at its owning tier, including a case that must decline.
Check its consequence at the next boundary and run the result on the
affected targets. For example, inspect fusion in Barb, look for the
eliminated buffer in claims, and check empty and shared inputs at runtime.

## Source lines

`faun build --symbols` and `faun report` record where source wrote the
program. Other builds record nothing.

- **Frontend** records the line of each expression and of each function's
  first clause.
- **Barb** keeps an expression's line where a pass copies it. An expression
  a pass writes is at the line of the expression it replaces, so inlined
  code keeps the callee's lines, and a call written at no line is at its
  caller's. A function a pass writes whole starts at none.
- **Machine IR** keeps the line of each call and of each value. What a pass
  writes in place of an operation is at that operation's line. An operation
  that returns no value has none, and a function a pass writes whole starts
  at none.
- **Selection** keeps a line in each instruction, and a target keeps one for
  each instruction it encodes. An instruction written for no line is at the
  line of the one before it.
- **Targets** write the lines. x86-64 Linux writes a DWARF row at each run
  of instructions written for one line.

A line decides nothing: calls that differ only by line are equal, and an
image is the same with and without them. A pass that walks bodies itself
sets the line it writes for: `TermArena::write_at` in Barb and
`Builder::in_place_of` in machine IR.

## Inspecting a program

`faun emit --list-passes` lists the passes in execution order for each
stage. Use `--after` to see a pass's output and `--only` to follow one
definition. Without `--after`, the command prints the end of the stage.

```sh
faun emit barb examples/hello.fn --after inline
faun emit machine examples/hello.fn --after simplify
faun emit claims examples/hello.fn --after place
faun emit target examples/hello.fn --only 'main!'
```

The claims view shows ownership operations on machine IR before fitting
function boundaries. Target preparation fits those boundaries first and
places claims during legalization.

Use `diff` to compare the input and output of a pass in one compilation.
Qualify a shared name with its stage. If a pass removes the selected
definition, the diff shows the deletion.

```sh
faun diff examples/hello.fn --pass inline
faun diff examples/hello.fn --pass machine:simplify --only 'main!'
faun time examples/hello.fn
```

`time` measures wall time from package resolution through image emission.
It skips writing and running the image. Each pass includes work since the
previous observation, including setup. The six indented rows break down the frontend subtotal. Tokenization and
parsing accumulate across the host and package modules as the compiler
discovers them. Loading includes reading the standard library snapshot,
reading sources, collecting declarations and linking imports. Resolution,
checking and lowering follow. CLI startup happens before timing starts.
URL package discovery is included in the packages row.

### Following a layout decision

Use the same target for each command. The target supplies bounds and
affects which functions survive optimization.

```sh
file=crates/cli/tests/report/tree.fn
faun report "$file" --target x86_64-linux --only Tree
faun emit barb "$file" --target x86_64-linux --facts --only tree
faun report "$file" --target x86_64-linux --only tree
faun report "$file" --target x86_64-linux
faun report "$file" --target mos6502-sim65
```

1. **What can the value be?** `emit barb --facts` annotates optimized
   types, functions and expressions. Use `--only tree` to isolate the
   builder or `report --only Tree` to inspect the type and its layout.
   Bounds are inclusive. `0..255` fits a byte and `1..` has no known
   upper limit. A tag bounds the constructor index.
   For `Tree`, tag 0 is `Leaf` and 1 is `Node`.
   Both children can hold either tag. This says nothing about tree depth.
   Missing bounds give no useful restriction. Earlier snapshots have different
   expressions, so only final Barb accepts annotations.
2. **What fits?** Machine lowering uses the demanded types, field bounds,
   recursion and target limits. The report shows why a recursive `Tree`
   needs a cell. On x86-64 its reference occupies eight bytes. A two-link
   region node occupies sixteen. On the 6502 the fixed heap rules out
   that region. Add `--runtime` to inspect individual loads and offsets.
3. **What crosses a call?** Read each machine parameter separately. A
   slice can pass a buffer reference plus scalar start and length values.
   References can be owned or borrowed. A copied address does not copy
   the object. Parameter numbers in Barb result paths start at one and
   refer to the original Barb signature, before splitting or erasure.
4. **Where is it built?** Barb can prove that a result borrows a slice or
   is eligible for a caller-owned region. Machine legalization decides
   whether to use that destination. Where a forest builder takes a hidden
   `destination` parameter, the report includes its frame address. A
   region allocation alone does not imply an extra parameter. Read
   `may build` as eligibility and `built` as a selected call site.

Use `report --only NAME` to read one type layout or function contract.
A function report includes destination calls involving that function.
The full report also includes the program-wide list families and storage
choices. Add `--runtime` to inspect a host routine by name. Use
`emit barb --facts` for the earlier view before machine lowering.

#### Does this function allocate or update in place?

```sh
file=crates/cli/tests/report/reuse.fn
faun report "$file" --target x86_64-linux --only 'main!'
faun report "$file" --target x86_64-linux --only bump
faun report "$file" --target x86_64-linux --only total
```

Read the summary as possible behavior across all branches and calls,
including recursive calls. When an effect comes only from callees, `via`
names one immediate callee to inspect. Here `main!` can allocate via
`build` and reuse cells via `bump`. Inside `bump`, an unshared cell can be
reused. A shared cell needs a fresh allocation. The `U32` reader `total`
does neither.

- **Faun heap allocation** follows calls to the allocator after legalization,
  including generated helpers. For example, `size` in `tree.fn` uses
  arbitrary-precision addition and can allocate even though it is pure.
  Stack frames are separate. Host routines have unknown effects, reported
  separately even when Faun heap allocation is `none`.
- **Mutation** describes buffer updates and cell reuse. A reference parameter
  alone says nothing about uniqueness. Initializing fresh storage and
  updating reference counts are outside this summary.
- **Buffer copies** distinguishes copying a shared buffer on loop entry
  from checking each update. An in-place update can still follow a copy
  or require more capacity.
- **Storage** counts direct sites before expansion into runtime helpers.
  A loop can execute one site many times.

#### Where the evidence lives

- `barb/src/program.rs` finishes target-specific rewrites before
  `facts::analyze` gathers ranges, recognized operations, purity, tree
  roles and other analyses. Earlier transforms such as fusion and cleanup
  query purity on their own versions of the call graph. Reusing those
  results after a rewrite could attach them to the wrong definitions.
- `barb/src/optimize.rs` keeps those facts with the final program and
  computes returned pieces and destinations together on first use.
  Both `emit barb --facts` and `report` read these tables.
- `barb/src/flow.rs` identifies reachable match arms and recursive
  calls in tail position. Barb also recognizes decimal builders, proves
  when a builder preserves ASCII, and finds walks that skip bytes until
  one equals a constant or a parameter every step passes on unchanged.
  Machine lowering decides whether a target can use these results, and
  skips such a walk's misses with one search for the byte.
- `barb/src/list_flow.rs` traces list origins, lengths and joins through
  calls and stored fields. Machine lowering requests this evidence when
  choosing bounded text layouts or explaining choices in a report.
  Machine layout assessment combines it with physical strides and buffer
  uses. On 64-bit targets, a list can store byte strings of at most 15
  bytes directly in its slots. Barb's field bounds screen candidates before
  Machine IR checks every store. A join can borrow a slot through the copy
  when its holder stays live and unchanged. Escaping values need their own
  buffer. Inline fields in records still require `FAUN_BOUNDED_TEXT`.
- `machine/src/ir/lower.rs` discovers demand and builds each machine
  contract once. Reporting reads result paths directly from optimized
  Barb without changing the contracts.
- `machine/src/ir/legalize.rs` reads the fitted contracts after claims
  placement. Legalization records storage choices as it emits operations.
  The report follows the resulting calls to summarize effects. See
  [memory](memory.md) for the runtime checks.

To test an optimization, use `support::storage_report` as in
[`compiler/storage.rs`](../../crates/cli/tests/compiler/storage.rs).
Look up the surviving function with `report.function(name)`. Use
`site_count` for direct operations, `has_effect` for behavior across calls
and `borrows_parameter` for a zero-based machine parameter.

## Rationale

### Why a first-order ANF core?

The fewer forms a core has, the less each pass has to handle. Barb has
five; every optimization, the evaluator and the validator read only those.
With no lambdas, every call names its callee, so inlining, recognition and
range analysis see the whole call graph. With ANF, every intermediate value
has a name to attach a fact to: its range, its length, whether it is the
result of a recognized operation.

The cost is that the frontend must destructure everything higher-level
before Barb sees it: blocks, records, tags, callbacks and generic code.

### Why monomorphize and remove function values before Barb?

So representation can follow the concrete type. `List(U8)` is a buffer of
bytes and a `List` of five-field records a buffer of flat elements, which
only a tier that knows the element type can choose. Generic code then
needs no boxed uniform representation and no runtime dictionary of
methods.

Function values go the same way. A callback is passed straight into a call
and never stored, so the frontend builds a definition for each set of
callbacks it is passed, and calling the parameter is a direct call. Barb
needs no closures, which would otherwise be allocated and called
indirectly.

The cost is code size and compile time, a copy for each type and each set
of callbacks. Two kinds of program would need unboundedly many copies and
are rejected: a recursive call at a larger type, and a recursive call
wrapping its callback in a new lambda in each recursive call.

### Why no LLVM or libc?

Barb's goals are to compete with LLVM in a fraction of the code, to make
better code on awkward targets such as the 6502, and to make a backend
easy to add. LLVM fits Faun's targets and its semantics badly:

- **The 6502** has three 8-bit registers, each with its own job. A general
  register allocator sees them as a hard coloring problem and fills the
  code with copies, as one LLVM-MOS contributor reports.
- **WebAssembly** wants structured control. LLVM's control flow graph has
  to be put back into structure by a Relooper; Faun's machine IR never
  flattens structure, and lowering it to jumps for x86 takes about fifteen
  lines.
- **Faun's semantics** let pure work be left out even where it would not
  have returned, and keep effects in order without a world value. Barb
  states those rules once and every pass keeps them; LLVM would need them
  expressed through its attributes.

Linux's system call interface is stable, so an x86-64 program needs
nothing else: no libc, no dynamic loader. WASI is the wasm32 target's
system interface and sim65's hooks the 6502's. The allocator, reference
counting, arbitrary-precision arithmetic and sequence buffers are routines
written in machine IR, so every target has the same ones.

The cost is everything LLVM would give for free: vectorization, a mature
register allocator, debug information, and more targets. Windows offers
no stable system call interface, so its target calls the system's
libraries. How a program reaches any other library is the open FFI
question in [effects](../language/forms/effects.md).

### Why does each target own everything below machine IR?

Because the targets want different things there. x86-64 and AArch64 share a
register allocator and nothing else: it is a library they opt into, not
part of what a target must be. WebAssembly lowers straight to its
structured stack machine and has no registers to allocate. The 6502 has
three registers with fixed jobs, so choosing instructions and choosing
locations are one problem, as nesfab treats them, and an x86-shaped
instruction container would force them apart. A target instruction form
shared by all would fit none of them, so the only boundary every target
meets is machine IR in, image out. The cost is that an algorithm useful
to two targets is written twice until both show the same contract, and
only then moved into a shared crate.

### Why semantics that no backend changes?

A program means the same on a 64-bit machine, in a 32-bit wasm module and
on an 8-bit processor with 16-bit addresses. So the source and Barb name no
width, layout, address or target intrinsic: a value is what it contains,
never where, and Barb chooses each type's representation. Representation can
then differ by target, as a file descriptor is a `U32` on Linux and WASI and
a `U16` on sim65, without a program noticing. Much of the test suite runs
the same programs on several targets.

The cost is that a program cannot ask for a layout, an instruction or a
calling convention. There is no inline assembly and no way to share a
struct with C, which FFI will have to answer.

### Why compile the whole program?

Specialization needs every call site to know which copies to make, and
callback lowering every callback a function is passed. A target supplies
only the routines the program reaches, and a host field nothing reads,
such as `args`, is never produced. Each is a fact about the program as a
whole that no separately compiled module could know.

The cost is that the standard library and every dependency are compiled
again with each program, from source. There are no binary libraries and
no separate compilation.

### Why is the standard library checked when the compiler is built?

Lexing, parsing, resolving and checking the library was 172 million of
the 176 million instructions an empty program took to compile, the same
work in every compile. The frontend now checks the library alone, and a
program against what that left. The compiler's build writes the checked
library as a snapshot built into the compiler, and a compile decodes it: 18 million instructions in
place of 155. An empty program compiles in a fifth of the instructions
and the suite's median program in 30% fewer.

- **Why not check library bodies only as a program reaches them?** It
  would leave lexing, parsing and resolving in every compile, and make
  the checker's order depend on the program.
- **Why serde and postcard?** It is the least code, and decoding builds
  the ordinary types, so nothing after it changes. rkyv reads in place,
  but every stage reads the ordinary types, so they would become generic
  over archived forms, and safe access validates the whole archive on
  each load. A hand-written encoding could decode one definition at a
  time, and is the most code to keep in step with the types.
- **Why can the snapshot not be stale?** It is built from the library
  text built into the same compiler, and none is read from disk. Where
  `FAUN_STD` names a directory, the library is checked from that text
  and no snapshot is read.
- **Why no snapshot of the host?** It is 420 lines, mostly signatures,
  and differs per target, so it is checked in each compile.
- **Why are a record's fields laid out by their names' spelling?**
  Checking the library first changed the order names were interned in,
  which was the order of layout, and moved seven programs' images. A
  layout now depends on the record's own names alone.

The costs are a compiler 3% larger, and a clean build about 15% longer,
since the frontend and serde are built a second time for the build
script. Decoding is half of what an empty program's compile still
takes. A table of separately encoded definitions, decoded as
specialization reaches them, is what would save most next.

### Why recognize by shape and never by name?

`Nat` is two constructors and a file of functions, `List` the same, and the
standard library is ordinary Faun. Barb recognizes what a definition
computes from its equations: addition over `Nat`'s constructors, a count of
a list, a bitwise walk. So a program's own `count` is returned from
the length a list stores, as the library's `len` is, and a type of one's own
with the same shape gets the same treatment. A recognition that misses
costs speed, never meaning: the definition runs as written.

Floats are recognized by their code instead. `F32` and `F64` are IEEE 754
formats written in Faun over `U32` and `U64` patterns, and no equation says
that a definition is IEEE 754's addition: recognizing correct rounding from
a body is beyond any recognizer. So Barb knows the standard's `add`, `sub`,
`mul`, `div`, `sqrt`, `fma` and the four roundings to an integer at each
float's own type, and `F64.product_error`, by fingerprint, a hash of
their code and all the code they reach after canonicalizing. Nothing is
taken from a name, and the frontend says nothing. The definitions stay and
run wherever nothing faster does, on a target without float instructions
such as the 6502, and `examples/floats/` is run both with the instructions
and walking every body to check them. Where only some processors of a
target have an instruction, as x86-64's FMA3, machine lowering keeps the
body and branches on what the target's start found, unless the target is
built for a level that has it. A level is a target of its own, from
`Target::levels`, that differs only in `instructions`. x86-64 builds for
x86-64-v3, which has FMA3, unless `--level` names another.
Machine lowering writes a recognized `product_error` as the product and a
fused multiply-subtract of it, and without one as its definition's test of
the exponents and Dekker's product inline, calling the body only past
Dekker's range. A target without float instructions leaves it
unrecognized.

## Related

- [Memory](memory.md): reference counting and reuse in the machine tier
- [Barb](barb.md) and its
  [README](../../crates/barb/README.md): the core's contract
- [Types](../language/types.md): inference, rows and monomorphization in the frontend
- [Functions](../language/values/functions.md): second-class callbacks
- [Floats](../language/values/floats.md): the float contract the recognized routines stand for
- [Effects](../language/forms/effects.md): bodyless definitions, and FFI left open
