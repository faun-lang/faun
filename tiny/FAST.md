# A general compiler that builds quickly

`tiny-fast` compiles any checked program on Linux x86-64. It reuses Faun's
parser and type checker, and replaces everything after them. All 81 benchmark
programs build and print the right output. Some features of the host,
such as tasks, sockets and child processes, are missing.

```sh
cargo build --release --locked -p faun-tiny --features barb --bin tiny-fast
target/release/tiny-fast examples/quicksort.fn /tmp/quicksort
```

`TINY_TIME=1` prints the time of each stage. `TINY_DUMP=1` prints the checked
program and the SSA of each function, with its place in the code.

## Stages

1. The frontend parses and checks the program and writes it as Barb, a small
   core language with only calls, constructors, constants and matches. Generics
   and closures are gone by then.
2. `info.rs` scans Barb once for what to expand in place, which functions
   recurse, and which values are better computed where they are used.
3. `lower.rs` and `arith.rs` walk each function once and write SSA in flat
   arrays.
4. `own.rs` goes backwards once. It drops unused code and adds the reference
   counting.
5. `alloc.rs` assigns registers and `emit.rs` writes x86-64.
6. `main.rs` writes the executable, with a runtime of about 12 KB that was
   compiled ahead of time from `runtime.c` and `stubs.s`.

Steps 3 to 5 see one function at a time and reuse their memory. Only the
constants and the numbering of functions are shared.

## One path for every type

A type becomes a few machine words, and nothing after `types.rs` knows which
type they came from.

- **Numbers.** A `Nat` is one word. Below 2^63 it's the value, and otherwise it
  points to a number of any size. The library's `U8` to `U64` are plain words.
- **Lists.** A list is a pointer to a buffer and a view, which holds a start and
  a length. Dropping elements only changes the view. A buffer has room at both
  ends, so adding to either end is cheap. Small elements take 1, 2 or 4 bytes.
- **Records and variants.** Up to six words travel in registers, and a variant
  has a tag and slots that its constructors share. Larger and recursive types
  live in cells.

Matching works on values that aren't built yet, so a function that returns
`Ok(x)` into a match on the result becomes a jump.

## Rules that keep programs from being very slow

None of these look for a particular program.

- The last use of a list changes it in place. Delayed values are computed in the
  order they stand in, so none of them holds on to a list for longer.
- The fields of a cell are read once. A second read would keep the cell, and
  with it every list inside, shared.
- A top-level value is computed once, when something first needs it.
- A function that only counts two numbers down starts on its last round. `Int`
  subtraction is written like that.
- Float literals are converted by the compiler.

There is no list fusion, no hoisting out of loops and no vectorizing yet, and a
`List.range` still builds its list.

## Checking

[fast.py](fast.py) runs programs built by both compilers and compares their
output and exit status. `faun-fuzz show SEED` prints random programs for it.
