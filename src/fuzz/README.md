# The fuzzer

The fuzzer generates random Faun programs that are built to type-check. It runs
each program in several ways, such as in an interpreter and as a wasm32 image,
and reports any that give different results.

```sh
cargo build --release -p faun -p faun-fuzz
faun-fuzz run --seconds 300             # five minutes from seed 0
faun-fuzz run --seed 3094 --count 1     # replay one seed
faun-fuzz run --incumbent OLD/faun      # against another compiler
faun-fuzz check --size 7 PROGRAM.fn     # one program written by hand
faun-fuzz show 3094                     # print a seed's program
```

It needs `wasmtime` and `sim65`, and for `--incumbent` a `python3` with the
package `wasmtime`.

The expected result comes from the reference, which is the machine IR
interpreter running the program without Barb's optimizer. A few programs can't
be lowered without the optimizer, so their reference is the interpreter with
it. These must all print the same output and exit with the same status:

- the interpreter with the optimizer, with 64-bit and with 32-bit words
- the images for x86-64 Linux, wasm32 and the 6502

Each program runs at a small size and at a larger one. The 6502 runs only the
small size.

| Difference | Meaning                                                   |
| ---------- | --------------------------------------------------------- |
| Wrong      | other output or status, a failed build, a crash or a hang |
| Exhausted  | a full heap or stack where the reference had room         |
| Live       | a heap block still claimed at exit                        |
| Unchecked  | the frontend or the reference failed on the program       |

**A program** always ends, uses every value it binds, and draws library calls
from the tables in `src/library.rs` and `src/library/`. A new library function
is one entry there. Its helpers match nested patterns, return early, pass
through states that call each other, and walk lists, texts and bytes; some are
generic and used at two types. Some programs bind scenes that share and drop
cells, or grow lists that something else still holds, since that is where
counts go wrong. About a third use maps and sets, and a quarter use floats, so
that the rest stay small enough for the 6502. A test in `src/generate.rs` lists
the shapes that the first 400 seeds must contain.

Types are written only in signatures, so about one program in a thousand
leaves a type that the frontend cannot infer, and is reported as Unchecked.

Each finding is a directory under `fuzz-findings`. `original.fn` is the
program, `minimized.fn` is a smaller one that fails the same way, and
`report.txt` has the output of both runs. The program isn't made smaller if it
only ran out of memory or stack, or if an earlier finding failed with the same
message.

When you fix a bug, move the small program to `src/cli/tests/found`. The tests
there run on x86-64 Linux, wasm32 and the 6502. To postpone a bug, put the
program in `known` with a line `# fails: TEXT`, where `TEXT` is part of the
failure as the summary prints it. The fuzzer then counts such failures as
known, and they no longer make the run fail.
