# Faun

Tutorial (soon) · Documentation (soon) · Specification (soon) ·
[Examples](https://faun-lang.github.io/examples/) ·
[Benchmarks](https://faun-lang.github.io/examples/benchmarks/) ·
[Install](#install)

Faun is a functional, statically typed language that compiles to native code.
It builds programs for Linux, Windows and macOS, for WebAssembly, and for
machines as small as an Arduino board and the Nintendo Entertainment System.
Values are immutable, so a list you pass to a function is still the list you
had when the function returns. You write recursive functions over plain data,
and the compiler turns them into the jumps and writes in place that you would
have written by hand in C.

```ruby
Tree : [Empty, Node(Tree, Tree)]

# A perfect tree `depth` levels below its root.
build : Nat -> Tree
build(0) -> Node(Empty, Empty)
build(depth) -> Node(build(depth - 1), build(depth - 1))

# How many nodes a tree has.
count : Tree -> Nat
count(Empty) -> 0
count(Node(left, right)) -> 1 + count(left) + count(right)

expect count(build(10)) == 2047
```

This is the benchmarks game's binary trees. There is no pointer in it, no
`malloc` and no `free`: the compiler frees each node after its last use. At
depth 21 the Faun program runs in 4.7 seconds. The game's C program, which
allocates every node with `malloc` and follows pointers to count them, takes
7.1 seconds built with `gcc -O3`.
[Both programs and the measurements](https://faun-lang.github.io/examples/binary-trees/)
are side by side.

## What it has

- Static types that are inferred. A signature is optional, and records and
  tags need no declaration.
- Pattern matching, which must cover every case.
- Integers that don't overflow. `Nat` and `Int` are as large as they need to
  be, and `U8` to `U64` wrap.
- Errors as values. `?` passes one to the caller, and the compiler infers
  the set of errors a function can return.
- Effects in the name. A function that does I/O ends in `!`, and can use only
  the files, streams or sockets it was passed.
- Tests beside the code. `expect` lines are run by `faun test`.
- Cross-compilation. `--target` builds for any of the targets from one machine.
- Small programs. Hello world is a 225-byte executable on Linux.

## What it doesn't have

- No null, no exceptions and no panics. Every operation returns a value.
- No mutation and no global state.
- No pointers, no references and no lifetime annotations.
- No garbage collector and no manual memory management. Values are counted,
  and one with a single owner is updated in place.
- No loops. Iteration is recursion or a list method, and a call in tail
  position is a jump.
- No dynamic dispatch. There are no traits, vtables or inheritance, and
  the target of every call is known when the program is compiled.
- No macros and no reflection.
- No hidden control flow: no destructors, no implicit conversions and no
  overloading by argument type.
- No LLVM and no libc. The compiler writes the executable itself.

[Anti-features](notes/anti-features.md) has the full list and the reason for
each.

## No built-in types

The compiler has no numbers and no lists of its own. The standard library
declares `Nat` as `[Zero, Succ(Nat)]` and writes `+` as two clauses of
recursion over those constructors. `List` is declared the same way, and
`F64` is IEEE 754 arithmetic written in Faun. The whole library is ordinary
Faun that you can read.

The compiler reads what a definition computes from its equations and gives it
the machine's version: addition over `Zero` and `Succ` becomes an add
instruction, and a list becomes a buffer that knows its length. It goes by
the shape of the code and never by a name, so the functions you write are
treated as the library's are:

```ruby
length : List(a) -> Nat
length([]) -> 0
length([_, *rest]) -> 1 + length(rest)

expect length([4, 5, 6]) == 3
```

This `length` does not walk the list. It compiles to the same instructions
as the library's `len`, which reads the length the buffer stores. A
definition the compiler does not recognize still means what it says, and
runs as written.

## Install

Build the compiler with the Rust toolchain that
[rust-toolchain.toml](rust-toolchain.toml) pins and a C compiler, or run
`nix develop` first to get both.

```sh
git clone https://github.com/faun-lang/faun
cd faun
cargo build --release
```

Save the first example as `tree.fn`, add a `main!`, and run it:

```ruby
main!(host) -> (
  host.println!("Hello, world!")
  host.exit!(0)
)
```

```sh
./target/release/faun test tree.fn
./target/release/faun run tree.fn
./target/release/faun build -o tree tree.fn
./target/release/faun build --target wasm32-wasi tree.fn
```

The targets are `x86_64-linux`, `x86_64-windows`, `aarch64-macos`,
`wasm32-wasi`, `mos6502-sim65`, `mos6502-nes` and `armv6m-mkr1010`. The
[standard library](crates/frontend/std/README.md) and the
[design notes](notes/README.md) describe the rest of the language, and
[brick breaker for the NES](crates/frontend/examples/nes/bricks/main.fn) is
a larger program to read.
