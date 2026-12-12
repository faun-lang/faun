# faun-fuzz

A differential fuzzer for the compiler. It generates random Faun programs
that are well-typed by construction, runs each one every way the compiler
can, and writes down where two ways disagree.

```
just fuzz --seconds 300                 # five minutes from seed 0
just fuzz --seed 5000 --count 2000      # a range of seeds
just fuzz --seed 3094 --count 1         # replay one seed
just fuzz --targets x86_64-linux,wasm32-wasi --jobs 12
just fuzz --incumbent ~/.cache/faun-eval/ratchet/compilers/COMMIT/faun
cargo run --release -p faun-fuzz -- show 3094   # print a seed's program
```

The run needs `wasmtime` and `sim65` on the `PATH`, as provided by `nix develop .#test`.
Every build and every run of a generated program is given a time limit
and an address-space limit, `--memory-mb`, 256 unless said; the reference
is evaluated by the command run again, under the same limits, so a
compiler that never ends is a finding. A long campaign on a shared
machine is best run under a cap on real memory as well:
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 -- just fuzz …`.
It prints how many programs it compared, what it skipped and each way a
program failed with the seeds that failed so, and exits with a failure if
any did. A run uses a copy of the compiler it started with, so the
checkout can be rebuilt while it runs; a tool it cannot start, such as a
simulator not on the `PATH`, stops it; and it writes down at most 300
findings.

## What a program is

A seed names a program, the same on every machine: a few declared tagged
types of one to five variants, some of them recursive; helpers, plain or
recursing down a list, a tree or a count; and a `main!` that reads a size
from its argument, binds values and prints them. Expressions are built for
a type wanted, from what is in scope, the helpers and the table of library
functions in `src/library.rs`. A new library function is one entry there;
one that replaces an element of a list says so, and each program rules
that out for some of its list types.

Values are numbers, strings, lists, tuples, records, `Result`s and the
declared types. Now and then `main!` binds a scene that shares cells and
drops them in an order chosen (`src/generate/cells.rs`): a tree built by a
fold, held by one parent or two, or twice by one, then a child kept after
its parent is dropped, or a spine walked down and dropped as it goes. A
deep tree, hundreds of nodes for each unit of size, is never printed or
passed to a helper, only matched at its top, so that what can run out of
stack is its release alone. Another scene keeps an element of a list,
often a string, after the list is dropped, and adds to it; a third grows
a list in a loop while something else still holds it. A fourth builds a
list of strings around the 8-byte and 16-byte inline limits
(`src/generate/texts.rs`), then sorts or filters it, changes its elements,
or keeps one after dropping the list. It also cuts a short piece from
longer text, stores it in a list, a record and a tree, then appends a
byte. Helpers that take turns walking a list may carry strings through
their tail calls.

About one program in eight is small enough for the 6502 to hold and
prints nothing: it exits with a status from 16 to 115 computed from
every value it binds.

Every program ends. A helper recurses only on something that shrinks, and
what a loop carries round cannot grow without bound: a `Nat` is reduced
below a bound each time, and a list or a tree gains a few elements at
most (`src/generate/steps.rs`).

## How a program is checked

The reference is the machine tier's interpreter run on the program
lowered for x86-64 with Barb's schedule skipped, which is the nearest
thing to what the source means. Each of these must print the same bytes
and exit with the same status:

- the interpreter with the schedule run,
- the interpreter with the schedule run on the program lowered for a
  32-bit word, so that the heap, regions and lists have the layouts a
  32-bit target gives them,
- the images built for x86-64 Linux, wasm32 under `wasmtime` and the 6502
  under `sim65`.

Each program runs at two sizes, a small one every machine holds and a
larger one the 6502 is not given. A difference is one of:

| Difference | Meaning                                                      |
| ---------- | ------------------------------------------------------------ |
| Wrong      | other output or status, a failed build, a crash or a hang    |
| Exhausted  | a full heap or stack (status 2 or 3) on one machine only     |
| Live       | other heap blocks still claimed at exit than there should be |
| Unchecked  | the frontend or the reference itself failed on the program   |

A wasm32 module whose stack is full traps; it is taken as status 3, as
the other machines' runtimes exit.

The interpreter counts the heap blocks still claimed when the program
exits (`natural::live_objects`). A generated program uses every value it
binds before its `exit!`, so it holds nothing then: the reference must
leave no block claimed, and the interpreter with the schedule run, where
it printed the same, as many as the reference; at 32 bits, where it
printed the same, none either. A program that exits while it still
holds a value may leave a different number with the schedule run, which
builds some cells later, and another at 32 bits; none is generated.

A run is skipped, and counted, where the 6502 has no room for the image,
where the 6502 runs out of heap or stack past size 0 and x86-64 and
wasm32 printed what the reference did, where the reference passes its
fuel, and where lowering needs what the schedule recognizes, in which case
the interpreter with the schedule run is the reference. A full heap or
stack on x86-64 or wasm32, or on the 6502 at size 0, is a finding.

## Findings

Each failing seed gets a directory under `fuzz-findings` (or
`--findings DIR`): `original.fn`, `minimized.fn` and `report.txt` with
both outputs. Failures are grouped by the way they fail, and only the
first program of each way is shrunk, for at most `--shrink-seconds`; a
wrong output is always shrunk. The shrinker rewrites the generator's own
typed program (`src/shrink.rs`), so what it leaves still type-checks.

A finding that is fixed becomes a program in `crates/cli/tests/found`,
which the test suite runs on every target: `NAME.fn`, and `NAME.out` with
the argument on its first line and the output after it.

## Two compilers

`just fuzz --incumbent FAUN` compares the checkout's compiler (or
`--faun`) with another, such as one `just eval::compare` has cached in
`~/.cache/faun-eval/ratchet/compilers`: it builds the same programs for wasm32
with both and runs them at `--size` (200) under `eval/wasm.py`, with the
Python of the evaluator's shell (`nix develop .#eval`). A program whose
output differs, or that takes over `--factor` (2) times the fuel or the
memory with the checkout's compiler, is written down and shrunk. It finds
a cliff such as #306's, which no single compiler's runs disagree about.

`known` holds programs that still fail, each with a comment saying how;
one moves to `crates/cli/tests/found` when it is fixed. A program there
with a line `# fails: TEXT`, TEXT being part of a way as the summary
prints it, makes a run count a program that fails only so apart, as
known: it is neither written down nor a failure of the run. `--known DIR`
reads another directory.
