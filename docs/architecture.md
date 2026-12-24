# Architecture

The whole repository on one screen:

```text
source ─ syntax ──── tokens and a tree, as written
         frontend ── every error a programmer can cause; types; desugaring;
                     one copy of each definition per type and callback
                          │  Barb: first-order, values only, five forms
         barb ────── what the program computes: fusion, recognition, ranges
                          │  Barb, and facts about it
         machine ─── how it is stored: layouts, counts, reuse, the runtime
                          │  machine IR: words, buffers, structured control
         targets/* ─ registers, calls, instructions, the executable
```

| Crate         | Owns                                                                                           |
| ------------- | ---------------------------------------------------------------------------------------------- |
| `diagnostics` | every sentence the compiler says, and how it is shown ([README](../src/diagnostics/README.md)) |
| `syntax`      | the lexer, the parser and the [grammar](../src/syntax/README.md)                               |
| `frontend`    | names, types, coverage, resources, packages ([README](../src/frontend/README.md))              |
| `barb`        | the core language and its optimizer ([README](../src/barb/README.md))                          |
| `machine`     | machine IR, [memory](memory.md), the runtime, and the `Target` trait                           |
| `regalloc`    | a register allocator and selector a target may use                                             |
| `targets`     | [a crate per machine](targets.md): x86-64, AArch64, wasm32, Armv6-M, the 6502                  |
| `driver`      | runs the line, and holds the standard library, checked in advance                              |
| `fetch`       | downloads the packages a program names by URL into the user's cache                            |
| `cli`         | the `faun` command, and the tests of whole programs                                            |
| `playground`  | the compiler for [a web page](https://faun-lang.org/play/), as WebAssembly                     |
| `fuzz`        | random programs, run every way the compiler can ([README](../src/fuzz/README.md))              |

| Folder     | Holds                                                                |
| ---------- | -------------------------------------------------------------------- |
| `library`  | the standard library, and each target's host under `library/targets` |
| `examples` | programs, and libraries that are packages of their own               |
| `docs`     | [the notes](README.md)                                               |

Four ideas explain most of the design:

- **Values, not places.** A program cannot name a layout, an address or an
  identity, so each tier below is free to choose one.
- **Shape, not name.** Numbers, lists and strings are ordinary Faun in
  `faun`. The compiler recognizes what a definition computes from its code. A
  miss costs speed, never meaning.
- **The whole program.** Every type, callback and call is known, so generic
  code becomes direct calls and nothing unused is built.
- **Facts derived, not declared.** A pass computes what it needs from the
  program as it stands, since a rewrite can make an older fact false.

With `--symbols`, each tier also carries the source line of every expression
to the debugger's tables, and `emit storage` carries its whole place: the
expression, and the calls it was inlined at. A pass writes at the place of what
it replaces, and a place decides nothing.

## Where a pass belongs

List the facts that prove the change safe, and those that decide whether it
pays. Make the decision at the first tier that has them.

| Facts the decision needs                                            | Owner      | Example                                                 |
| ------------------------------------------------------------------- | ---------- | ------------------------------------------------------- |
| The programmer's words, types                                       | Frontend   | Report an unknown name                                  |
| Constructors, recursion, evaluation order, purity, readers, lengths | Barb       | Feed a producer directly to its only consumer           |
| Layouts, aliases, capacity, claims, last uses of storage            | Machine IR | Decide whether an append can reuse the allocation       |
| Calling convention, registers, instruction costs                    | Target     | Fit a loop's arguments to the registers a call can pass |

- A list with one reader may still share its buffer. Barb can remove the
  list, and machine IR still protects the buffer's other owners.
- If a pass has to recognize a fold from loads and branches, Barb had the
  equation. Move the decision up.
- Barb splits what waits in a task into states, as only it has effects, recursion and
  the locals that are read later ([tasks](tasks.md)).
  The library decides everything else about tasks.
- When a decision spans tiers, record the proof in Barb and lower it once.
  Pass a target's limit explicitly to whoever needs it.
- If a later pass exposes another case, reuse the rule at a named point in
  the schedule.

Test the rewrite, a case it must decline, and the result on the targets it
affects.

## Seeing what the compiler did

```sh
faun emit --list-passes                 # the passes of each stage, in order
faun emit barb f.fn --only main!        # barb, machine, claims or target
faun emit barb f.fn --facts             # with ranges and other facts
faun emit storage f.fn                  # what each definition does with memory
faun emit storage f.fn --facts          # layouts and machine contracts
diff <(faun emit barb f.fn --after A) <(faun emit barb f.fn --after B)
faun build --symbols -o f f.fn          # names and frames for `perf`
faun census f.fn -- ARGS                # heap blocks, as JSON; --code counts instructions
```

Use one `--target` throughout, since it decides ranges and what survives.

- **`emit storage`** answers "does this function allocate?" for the
  definitions of the source, in [tags](memory.md#seeing-what-a-program-does).
  With `--facts` it describes each machine function instead. That summary
  covers every branch and callee, and `via` names one callee to look at
  next. A borrowed parameter is copied by address alone. `Host reads` says
  where each read puts its bytes: after a list it is passed, or in a new
  buffer and why.
- **`census`** runs on x86-64 Linux. A block is one grant from the heap, so
  a run of cells or a region's chunk counts once. `peak_live` and
  `peak_extent` are snapshots by request site. Measure time and memory in an
  ordinary build.

## Why this shape

- **Why a first-order core?** Every call names its callee, so inlining,
  recognition and range analysis see the whole call graph, and every
  intermediate value has a name to attach a fact to. The frontend pays by
  removing everything higher-level first.
- **Why a copy per type and callback?** Representation can follow the
  concrete type: `List(U8)` is bytes. No dictionaries, no closures. The cost
  is code size, and two kinds of program that would need endless copies are
  rejected: recursion at a growing type, and recursion wrapping its callback
  again.
- **Why no LLVM or libc?** To make good code for awkward machines in a
  fraction of the size. LLVM's allocator fits the 6502 badly, its flow graph
  loses the structure WebAssembly needs, and it would need Faun's rules
  about effects and hangs expressed as attributes. The cost is that
  vectorization, debug information and each new target are ours to write.
- **Why does a target own everything below machine IR?** WebAssembly has no
  registers, and the 6502 has three with fixed jobs. One instruction form
  would fit neither. Machine IR in and an image out is the whole contract.
- **Why compile the whole program each time?** Specialization needs every
  call. The standard library and each target's host packages are checked when
  the compiler is built and stored in it, one snapshot for each target.
  `FAUN_LIBRARY` names a directory to read them from instead.
- **Why are floats recognized by a fingerprint?** No equation shows that
  code rounds as IEEE 754 does. So Barb knows the exact code of the library's
  float routines ([floats](ranges.md#floats)).
