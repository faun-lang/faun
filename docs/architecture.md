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

| Crate         | Owns                                                                                       |
| ------------- | ------------------------------------------------------------------------------------------ |
| `diagnostics` | every message the compiler prints, and its layout ([README](../src/diagnostics/README.md)) |
| `syntax`      | the lexer, the parser and the [grammar](../src/syntax/README.md)                           |
| `frontend`    | names, types, coverage, resources, packages ([README](../src/frontend/README.md))          |
| `barb`        | the core language and its optimizer ([README](../src/barb/README.md))                      |
| `machine`     | machine IR, [memory](memory.md), the runtime, and the `Target` trait                       |
| `regalloc`    | a register allocator and selector a target may use                                         |
| `targets`     | [a crate per machine](targets.md): x86-64, AArch64, wasm32, Armv6-M, the 6502              |
| `driver`      | runs the stages in order, and stores the checked standard library                          |
| `fetch`       | downloads the packages a program names by URL into the user's cache                        |
| `cli`         | the `faun` command, and the tests of whole programs                                        |
| `playground`  | the compiler for [a web page](https://faun-lang.org/play/), as WebAssembly                 |
| `fuzz`        | random programs, run every way the compiler can ([README](../src/fuzz/README.md))          |

| Folder     | Holds                                                                |
| ---------- | -------------------------------------------------------------------- |
| `library`  | the standard library, and each target's host under `library/targets` |
| `examples` | programs, and libraries that are packages of their own               |
| `docs`     | [the notes](README.md)                                               |

A Faun program can't choose a value's layout, ask where it is stored, or ask
whether two values are the same object. That leaves the compiler free to choose
each value's layout, and to copy, share or overwrite it.

Numbers, lists and strings are defined in ordinary Faun code, in the `faun`
package. For example, `+` on `Nat` is a recursive function. The compiler can
tell from the body that it's addition, and uses the processor's add instruction
when the numbers fit in a machine word. If you write your own number type, the
compiler can recognize its arithmetic too. When it misses an operation, the
program still gives the right answer but may run slower. Floats work
[differently](#why-are-floats-recognized-by-a-fingerprint).

The compiler reads the whole program at once, so it knows every type, callback
and call. It turns generic code into direct calls, and builds only the functions
the program uses.

Each pass computes the facts it needs from the current program, because an
earlier pass may have changed it.

With `--symbols`, each tier passes on the source line of every expression, and
the debugger's tables are built from those. For `emit storage`, they also pass
on the expression itself and the calls it was inlined through. When a pass
replaces an expression, the new code gets the location of the old one.
Locations don't affect the code that is generated.

## Where a pass belongs

| Facts the decision needs                                            | Owner      | Example                                                 |
| ------------------------------------------------------------------- | ---------- | ------------------------------------------------------- |
| The programmer's words, types                                       | Frontend   | Report an unknown name                                  |
| Constructors, recursion, evaluation order, purity, readers, lengths | Barb       | Feed a producer directly to its only consumer           |
| Layouts, aliases, capacity, claims, last uses of storage            | Machine IR | Decide whether an append can reuse the allocation       |
| Calling convention, registers, instruction costs                    | Target     | Fit a loop's arguments to the registers a call can pass |

- A list with one reader may still share its buffer with other lists. Barb can
  remove the list, and machine IR keeps the buffer safe for the other lists.
- If every reader of a group sums the same field, [Barb](../src/barb/src/grouped.rs)
  can add that field to a running total as each member arrives. It follows the
  group through pairs, even when the pairs are sorted. The total is an ordinary
  natural number. Machine IR uses its bounds to choose how to store it.
- Splitting a task where it waits belongs to Barb, which can see effects,
  recursion and the locals that are read afterwards. The library implements the
  rest of [tasks](tasks.md).

## Seeing what the compiler did

```sh
faun emit barb f.fn --after help        # the passes of a stage, in order
faun emit barb f.fn --only main!        # barb, machine, claims or target
faun emit barb f.fn --facts             # with ranges and other facts
faun emit storage f.fn                  # what each definition does with memory
faun emit storage f.fn --facts          # layouts and machine contracts
diff <(faun emit barb f.fn --after A) <(faun emit barb f.fn --after B)
faun build --symbols -o f f.fn          # names and frames for `perf`
faun census f.fn ARGS                   # heap blocks, as JSON; --code counts instructions
```

Use the same `--target` for every command. The target affects number ranges and
which code is left after optimization.

- **`emit storage`** answers "does this function allocate?" for the
  definitions of the source, in [tags](memory.md#seeing-what-a-program-does).
  With `--facts` it describes each machine function instead, including all its
  branches and the functions it calls. `via` names one of those functions to
  look at next. For a borrowed parameter, only the address is copied.
  `Host reads` shows whether each read adds its bytes to a list it was passed or
  to a new buffer, and gives the reason for a new buffer.
- **`census`** runs on x86-64 Linux. It counts each block the heap
  hands out, so a run of cells or a region's chunk counts once. `peak_live` and
  `peak_extent` show the heap at its peak, grouped by the place that asked for
  the memory. Use an ordinary build to measure time and memory.

## Why this shape

### Why is the core language first-order?

Every call in Barb names the function it calls, so inlining, recognition and
range analysis can see the whole call graph. Every intermediate value also has a
name, so a pass can record facts about it. The cost is that the frontend has to
remove callbacks and other higher-level features first.

### Why compile a copy for each type and callback?

Each copy can use the best layout for its type. A `List(U8)` is stored as plain
bytes, for example. The cost is larger binaries. Two kinds of program would need
endless copies, so the compiler rejects them: recursion where the type grows at
each call, and recursion that wraps its callback in another one each time.

### Why no LLVM or libc?

Faun targets machines that LLVM handles poorly, and its own backend is much
smaller. LLVM's register allocator doesn't suit the 6502, and its control flow
graph loses the structure that WebAssembly needs. We would also have to express
Faun's rules about effects and infinite loops as LLVM attributes. The cost is
that we write vectorization, debug information and each new target ourselves.

### Why does each target do everything after machine IR?

WebAssembly has no registers, and the 6502 has three with fixed uses, so one
shared instruction format would suit neither. A target receives machine IR and
returns an executable image.

During preparation, legalization replaces operations on cells and buffers
with memory accesses and calls. Target acceptance and instruction selection
use the same [primitive operations](../src/machine/src/ir/primitive.rs).
`Program::primitive` borrows argument lists from the existing instruction
pools. It returns `None` for any operation that still needs legalization.
Each target also checks which primitives it supports.

### Why compile the whole program each time?

The compiler has to see every call to make the specialized copies. The standard
library and each target's host packages are checked when the compiler is built,
and stored in it as one snapshot per target. A compile decodes only the
definitions, types and interfaces that the program needs. Set `FAUN_LIBRARY` to a directory
to read them from there instead.

### How does Barb tell that a function adds two numbers?

For a function `f` like [`Nat.add`](../library/nat.fn), Barb tries two
inputs. It checks that `f(0, y)` returns `y` and that `f(Succ(n), y)` returns
`Succ(f(n, y))`. The [partial evaluator](../src/barb/src/partial.rs)
leaves the recursive call in the result so the [arithmetic
proof](../src/barb/src/arithmetic.rs) can check both arguments. Once the
proof succeeds, Barb can use addition to check the definition of multiplication.

The same evaluator follows bindings, calls and matches for bit operations
and list walks. Each proof chooses the values it needs to keep. If the
evaluator runs out of work or reaches a call it cannot account for,
Barb leaves the operation unrecognized.

### When can Barb unfold a recursive call?

A tree walk can stop at `Give(x)` and return `x` even when both `x` and
the rest of the tree are unknown. The [partial evaluator](../src/barb/src/partial/step.rs)
tracks fields by position. If a field was built with a known constructor,
only its arm contributes calls. Otherwise Barb counts calls in every arm.
Each recursive call must descend to a field of the original node.

The [inliner](../src/barb/src/inline.rs) budgets for the whole walk,
including repeated visits and extra copies of helpers. A short list needs
one plan for its repeated step. The [rewriter](../src/barb/src/normalize/semantic.rs)
preserves the order of effects.

### What stays fixed in a loop?

In `walk(left - 1, next, width)`, the third parameter keeps its value.
Barb can prove that `[1, width, width + 1, width * 2]` stays fixed even
when it has no value for `width`. The [partial evaluator](../src/barb/src/partial/closed.rs)
checks that each input is fixed and each call is pure. The same check
finds computations that can become shared constants in a helper.

If the loop only reads the list with `steps.get(i)`, Barb can
[match on the index](../src/barb/src/lift/lookup.rs) and return the
corresponding element. The last arm handles an out-of-bounds index.
The list then has no readers and cleanup removes it. This works for
up to eight directly constructed elements, the same limit as unfolding
a short fold. The loop body is never copied for this lookup.

### Why are floats recognized by a fingerprint?

The compiler can't work out from the code that a routine rounds the way
IEEE 754 requires. Instead, Barb has a hash of each float routine in the library
([floats](ranges.md#floats)).
