# The fuzzer

Generates random Faun programs that type-check by construction, runs each
every way the compiler can, and writes down where two ways disagree.

```sh
cargo build --release -p faun -p faun-fuzz
faun-fuzz run --seconds 300             # five minutes from seed 0
faun-fuzz run --seed 3094 --count 1     # replay one seed
faun-fuzz run --incumbent OLD/faun      # against another compiler, such as
                                        # ~/.cache/faun-compare/COMMIT, which
                                        # `just compare` leaves
faun-fuzz show 3094                     # print a seed's program
```

It needs `wasmtime` and `sim65` on the `PATH`, as `nix develop .#test` has.

**The reference** is the interpreter of machine IR on the program with
Barb's optimizer skipped. Each of these must print the same and exit with
the same status: the interpreter with the optimizer run, the same for a
32-bit word, and the images for x86-64 Linux, wasm32 and the 6502. A program
runs at a small size, and at a larger one that the 6502 is not given.

| Difference | Meaning                                                   |
| ---------- | --------------------------------------------------------- |
| Wrong      | other output or status, a failed build, a crash or a hang |
| Exhausted  | a full heap or stack on one machine only                  |
| Live       | a heap block still claimed at exit                        |
| Unchecked  | the frontend or the reference failed on the program       |

**A program** always ends, uses every value it binds, and draws library calls
from the table in `src/library.rs`. A new library function is one entry
there. Some programs bind scenes that share and drop cells, or grow lists
that something else still holds, since that is where counts go wrong. Others
print from inside arguments, conditions, arms, callbacks and helpers that
fail, so that an effect moved, repeated or dropped changes what is printed.

**A finding** is a directory under `fuzz-findings`, with the program, a
smaller one that fails the same way, and both outputs. When it is fixed, the
small one moves to `src/cli/tests/found`, which the tests run on every
target. Until then it can wait in `known`, with a line `# fails: TEXT`, and
no longer fails a run.
