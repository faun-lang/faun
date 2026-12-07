# Architecture

This note owns the shape of the compiler: the tiers a program passes
through, what each tier decides and leaves to the next, and the three
targets at the bottom. A Faun program is checked and made first-order in
the frontend, optimized as Barb, given a representation in machine IR, and
written out by a target for x86-64 Linux, wasm32 WASI, or the 6502 under
cc65's sim65 simulator. A fourth, for Apple Silicon macOS, takes only a
baseline so far: exiting, the argument count and writes of static data. The 6502's code generator
writes for a second machine too, a Nintendo Entertainment System, whose
cartridge is the same instructions around a different memory and host. A
fifth writes Thumb for a microcontroller board, an
[Arduino MKR WiFi 1010](../../crates/targets/armv6m-mkr1010/README.md). How values are counted and reused in memory is in
[memory](memory.md).

## The tiers

```text
source      → frontend   names, types, coverage, specialization, resources
            → Barb       first-order values; optimization and recognition
            → machine IR representation, ownership, structured control
            → target     registers, calling convention, encoding, image
```

**The frontend** (`crates/frontend`) is a line of stages, each taking the
program as one tree: loading, resolution, type checking, specialization,
callback lowering and pattern compilation, then Barb lowering for an
application. It finds every error a programmer can cause, desugars all
syntax into calls, constructors and matches, and hands Barb a typed,
monomorphized, first-order program. A library stops before Barb. Its
[README](../../crates/frontend/README.md) is its contract, including what
syntax is blessed to.

**Barb** (`crates/barb`, its own crate) is a first-order language in A-normal
form (ANF), where every argument is a local and anything else is bound
first:

```text
body ::= (x = expr)* expr
expr ::= x | Ctor(x*) | value | name(x*) | match x { arm* }
arm  ::= Ctor(x*) -> body
```

A type is a name with constructors. `if` is a match on `Bool`, records and
tuples are one-constructor types, numbers are recursion over constructors.
A definition with no body is one the target computes, an effect among
them. Barb's [README](../../crates/barb/README.md) is its contract;
[barb](barb.md) is the short form.

**Machine IR** (`crates/core/src/ir`) decides how each value is held: as
a word, a number known to fit some width, an arbitrary-precision natural, a
counted cell, or a sequence buffer. It places reference counts, lays out
data, and keeps control structured: regions take parameters, and a loop
stays the tail call it was written as. A short fixed schedule of passes
follows lowering.

**A target** (`crates/targets/x86-64-linux`, `crates/targets/wasm32-wasi`,
`crates/targets/mos6502-sim65`) first fits the program to its word and its call
budget, then legalizes it: every count, allocation and buffer becomes
loads, stores and calls to routines generated in machine IR. Then it emits.
x86-64 allocates registers in a crate of its own, `crates/x86-64`, and its two
targets write the image: Linux's is a static ELF that makes system calls
itself, and [Windows's](../../crates/targets/x86-64-windows/README.md) a PE
that calls the functions of Windows; wasm32 writes a module importing WASI; the 6502 target holds a
16-bit word as two bytes and writes a sim65 image, or as `mos6502-nes` a
cartridge: its [notes](../../crates/targets/mos6502-sim65/NOTES.md) say how
the two machines differ.

The crates follow the tiers, each depending only on those above it, and
one crate joins them:

```text
faun-barb      Barb (read as `barb`), with the indices, IEEE float
               operations and number bounds every tier below reads
faun-frontend  source to Barb, on faun-barb alone
faun-core      machine IR, platform, shared codegen, on faun-barb
faun-regalloc  register allocation, for targets with a register file
faun-x86-64    x86-64 code, for targets whose processor runs it
faun-thumb     Armv6-M Thumb code, for boards whose processor runs it
faun-<target>  one target each, on faun-core and what it shares of these
faun-driver    the line: source, Barb, optimized Barb, machine IR,
               image, on faun-frontend, faun-barb and faun-core
faun           the command: chooses the target, on all
```

Barb being a crate of its own keeps its interface what it is `pub`: the
frontend builds a program with it, the machine tier reads one back with
its facts, and nothing else of it crosses. A change below Barb rebuilds
nothing of it, nor of the frontend. Barb's own test fixtures reach the
tiers below through its `test-support` feature, which only their
dev-dependencies turn on.

The frontend reads a target as a `faun_frontend::Platform`: the name that
says which target's package a program is checked against, and which
routines consume their first argument. The routines themselves (`faun_core::platform`) are written in machine IR's
classes and declared into machine programs, so they stay with the machine
tier, and `faun_driver::platform` reads a frontend's `Platform` off a
target. The driver depends on no target: the command names the targets
and every target compiles by the one line the driver runs. A target's
tests run the whole line with the driver as a dev-dependency.

`faun emit barb FILE`, `faun emit machine FILE` and `faun emit target FILE`
print each stage. A definition counting a list appears in Barb as

```text
count(v0: List<Str>) -> Nat = <length>
```

Barb recognized it as a list's length, so machine IR reads the length the list
holds and walks nothing.

## Rationale

### Why a first-order ANF core?

The fewer forms a core has, the less each pass has to handle. Barb has
five; every optimization, the evaluator and the validator read only those.
With no lambdas, every call names its callee, so inlining, recognition and
range analysis see the whole call graph. With ANF, every intermediate value
has a name to hang a fact on: its range, its length, whether it is the
answer of a recognized operation.

The cost is that the frontend must destructure everything higher-level
before Barb sees it: blocks, records, tags, callbacks and generic code.

### Why monomorphize and remove function values before Barb?

So representation can follow the concrete type. `List(U8)` is a buffer of
bytes and a `List` of five-field records a buffer of flat elements, which
only a tier that knows the element type can choose. Generic code then
needs no boxed uniform representation and no runtime dictionary of
methods.

Function values go the same way. A callback is passed straight into a call
and never held, so the frontend makes a definition for each set of
callbacks it is passed, and calling the parameter is a direct call. Barb
needs no closures, which would otherwise be allocated and called
indirectly.

The cost is code size and compile time, a copy for each type and each set
of callbacks. Two kinds of program would need unboundedly many copies and
are rejected: a recursive call at a larger type, and a recursive call
wrapping its callback in a new lambda each time round.

### Why no LLVM or libc?

Barb's goals are to compete with LLVM in a fraction of the code, to make
better code on awkward targets such as the 6502, and to make a backend
easy to add. LLVM fits none of the three targets well:

- **The 6502** has three 8-bit registers, each with its own job. A general
  register allocator sees them as a hard coloring problem and fills the
  code with copies, as one LLVM-MOS contributor reports.
- **WebAssembly** wants structured control. LLVM's control flow graph has
  to be put back into structure by a Relooper; Faun's machine IR never
  flattens structure, and lowering it to jumps for x86 takes about fifteen
  lines.
- **Faun's semantics** let pure work be left out even where it would not
  have come back, and keep effects in order without a world value. Barb
  states those rules once and every pass keeps them; LLVM would need them
  expressed through its attributes.

Linux's system call interface is stable, so an x86-64 program needs
nothing else: no libc, no dynamic loader. WASI is the wasm32 target's
system interface and sim65's hooks the 6502's. The allocator, reference
counting, arbitrary-precision arithmetic and sequence buffers are routines
written in machine IR, so every target has the same ones.

The cost is everything LLVM would give for free: vectorization, a mature
register allocator, debug information, and more targets. Scalar C still
runs spectral norm 1.54 times as fast. macOS and Windows offer no
stable system call interface, so a target for either will need their
system libraries; how is part of the open FFI question in
[effects](../forms/effects.md).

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
width, layout, address or target intrinsic: a value is what it holds, never
where, and Barb chooses each type's representation. Representation can
then differ by target, as a file descriptor is a `U32` on Linux and WASI and
a `U16` on sim65, without a program noticing. Much of the test suite runs
the same programs on all three targets.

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
program against what that left. The command's build script
(`crates/cli/build.rs`) writes the checked library as a snapshot built
into the compiler, and a compile decodes it: 18 million instructions in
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
a list, a bitwise walk. So a program's own `count` above is returned from
the length a list holds, as the library's `len` is, and a type of one's own
with the same shape gets the same treatment. A recognition that misses
costs speed, never meaning: the definition runs as written.

Floats are recognized by their code instead. `F32` and `F64` are IEEE 754
formats written in Faun over `U32` and `U64` patterns, and no equation says
that a definition is IEEE 754's addition: recognizing correct rounding from
a body is beyond any recognizer. So Barb knows the standard's `add`, `sub`,
`mul`, `div` and `sqrt` at each float's own type by fingerprint, a hash of
their code and all the code they reach after canonicalizing. Nothing is
taken from a name, and the frontend says nothing. The definitions stay and
run wherever nothing faster does, on a target without float instructions
such as the 6502, and `examples/floats/` is run both with the instructions
and walking every body to check them.

## Open questions

The x86-64 code generator (`crates/x86-64`) began as an
experimental second backend with its own copy of the machine tier, beside
a stock emitter and a stock lowering; the [experiment contract](../../crates/frontend/examples/benchmarks-game/LAB.md) describes
how the two were compared. The experiment's lowering became the only one
and its emitter the only x86-64 one, so every target now reads the same
machine IR. Its [README](../../crates/targets/x86-64-linux/README.md)
keeps what was measured along the way.

## Related

- [Memory](memory.md): reference counting and reuse in the machine tier
- [Barb](barb.md) and its
  [README](../../crates/barb/README.md): the core's contract
- [Types](../types.md): inference, rows and monomorphization in the frontend
- [Functions](../values/functions.md): second-class callbacks
- [Floats](../values/floats.md): the float contract the recognized routines stand for
- [Effects](../forms/effects.md): bodyless definitions, and FFI left open
