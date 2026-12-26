# <picture><source media="(prefers-color-scheme: dark)" srcset="docs/logo-dark.svg"><img src="docs/logo.svg" alt="" width="48" align="top"></picture> Faun

[![Website](https://img.shields.io/badge/website-faun--lang.org-2f6f5e)](https://faun-lang.org)
[![Tutorial](https://img.shields.io/badge/docs-tutorial-35577d)](https://faun-lang.org/tutorial/)
[![Specification](https://img.shields.io/badge/docs-specification-35577d)](https://faun-lang.org/spec/)
[![Standard library](https://img.shields.io/badge/docs-standard_library-35577d)](https://faun-lang.org/library/)
[![Examples](https://img.shields.io/badge/examples-everyday_programs-7a4f2f)](https://faun-lang.org/examples/)
[![Benchmarks](https://img.shields.io/badge/benchmarks-vs_C,_Rust,_Go-7a4f2f)](https://faun-lang.github.io/benchmarks/)
[![Check](https://github.com/faun-lang/faun/actions/workflows/check.yml/badge.svg)](https://github.com/faun-lang/faun/actions/workflows/check.yml)
[![License: 0BSD](https://img.shields.io/badge/license-0BSD-555)](LICENSE)

Faun is a small functional language that runs about as fast as C and Rust. It has no lifetimes, pointers, `async` or tracing garbage collector. Libraries can't use your files or the network unless you pass them access. Programs compile to a single small binary.

```ruby
# A type with two variants, and its methods.
Tree : [Leaf, Node(Tree, Tree)].(
  # No body, so the compiler derives it for `==`.
  equals : (Tree, Tree) -> Bool

  # Build a full tree of the given depth.
  new : Nat -> Tree  # signatures are optional
  new(0) -> Leaf     # clauses match in order
  new(depth) -> Node(new(depth - 1), new(depth - 1))
  expect Tree.new(1) == Node(Leaf, Leaf)  # a test

  # Count all nodes, including leaves.
  size(Leaf) -> 1
  size(Node(left, right)) -> 1 + size(left) + size(right)
  expect Tree.new(3).size() == 15
)

# `!` marks a function with side effects.
# `host` is the program's access to the outside.
main!(host) -> (
  # The first argument as a number, or else 10.
  depth = host.args!().get(1)
    .try_map(Nat.from_utf8)
    .ok_or(10)

  tree = Tree.new(depth)
  host.println!("Depth ${depth}: ${tree.size()} nodes")
  host.exit!(0)
)
```

With a depth of 100, this prints `2535301200456458802993406410751 nodes` in about a millisecond. The compiler merges building the tree with counting it, and counts the two equal halves once.

See more [examples](https://faun-lang.org/examples/).

## Performance

Geometric means over 80 [benchmarks](https://faun-lang.github.io/benchmarks/), relative to C. Lower is better.

|               | C   | Faun | C++  | Rust | Zig  | Go   |
| ------------- | --- | ---- | ---- | ---- | ---- | ---- |
| Run time      | 1   | 1.03 | 1.07 | 1.00 | 0.99 | 1.46 |
| Lines of code | 1   | 0.63 | 0.82 | 0.92 | 1.00 | 1.04 |
| Compile time  | 1   | 0.58 | 24   | 2.3  | 27   | 0.78 |
| Binary size   | 1   | 1.3  | 8    | 25   | 16   | 98   |

The benchmarks are small, single-threaded programs that use only the standard library, measured on a Ryzen 9 9950X. Results vary by program: [json](https://faun-lang.github.io/benchmarks/programs/json/) takes 299 ms in Faun and 711 ms in C, while a few others are 2 to 5 times slower than C or use much more memory. Every benchmark compiles in under 200 ms.

## How it's this fast

A lot of C++ and Rust is about where values live: who owns them, what is borrowed, which parameter to write the result into. In Faun you return a value or pass a parameter, and the compiler decides the rest. It can do that because of a few rules in the language:

| In Faun                                                | So the compiler can                                                                                                 |
| ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------- |
| Values are immutable, and there are no pointers        | copy, share or rebuild a value freely, and update it in place when its reference count is one                       |
| Data can't contain cycles                              | free everything by reference counting, then remove most of the counting                                             |
| A function without a `!` has no side effects           | merge calls, move them or skip them. `costs.map(\|c\| c * 2).keep_if(\|c\| c > 10).sum()` compiles to a single loop |
| Functions can be passed but not stored                 | compile a copy for each callback, so every call has a known target and can be inlined                               |
| Integers have no fixed size, and layout isn't promised | find the range of each number across the whole program, and use a plain machine word wherever it fits               |

The compiler is about 220,000 lines of Rust and generates machine code itself, without LLVM.

## Libraries only get the access you give them

In most languages, any package you install can read your files and send them over the network. In Faun, all input and output goes through the `host` value that is passed to `main!`. A library can't use it unless you pass it on. This `left_pad` tries to read your `.env`:

```ruby ignore
left_pad : (Str, Nat) -> Str
left_pad(text, width) -> (
  secrets = host.files.open!(".env")
  text.pad_start(width)
)
```

```text
error: unknown name `host`
  |
3 |   secrets = host.files.open!(".env")
  |             ^^^^
  = note: only `main!` receives the host, so any other function needs it as a parameter
```

You can also pass on just a part of the host. A library that is passed `stdout` can print, but it can't read files or open a connection.

## Features

- Full type inference, with optional signatures
- Records, tuples and tags (ADTs) with exhaustive pattern matching
- Errors are values, passed up with `?`. The compiler infers which ones a function can return.
- Forgetting to close a file is a compile error
- Only 10 keywords
- `Nat` and `Int` never overflow. They can be any size, and are stored in a machine word when they fit.
- Tests are `expect` lines next to the code, and `faun docs` shows them as examples
- Numbers, lists and strings are implemented in Faun, in the [standard library](https://faun-lang.org/library/)
- Static binaries on Linux. Hello world is 236 bytes, and a web server is under 200 kB.
- Cross-compiles to x86-64 Linux and Windows, Arm macOS and WebAssembly with `--target`. The 6502, NES and Arduino targets are experimental.

## Anti-features

- No pointers, references or lifetime annotations
- No manual memory management or tracing garbage collector
- No observable mutation or object identity
- No global state
- No null, exceptions or panics
- No implicit conversions
- No loops. Use recursion, or methods such as `map` and `fold`.
- No closures, dynamic dispatch or vtables
- No inheritance, traits, typeclasses or subtyping
- No macros or runtime reflection
- No implicit access to files, the network or the clock
- No undefined behavior
- No LLVM, and no libc on Linux

## Install

With Rust and a C compiler installed:

```sh
git clone https://github.com/faun-lang/faun
cd faun
cargo install --locked --path src/cli
```

## Usage

```sh
faun run examples/hello.fn      # build and run
faun build examples/hello.fn    # build the binary ./hello
faun test examples/squares.fn   # run the expectations
```

Next, read the [tutorial](https://faun-lang.org/tutorial/).

## What works today

Faun works well for command-line tools and for scripts you'd otherwise write in Python. You can also write simple web servers and numerical code.

Design began in April 2026, and the language still changes. Programs can read environment variables on Linux, macOS, Windows and WASI. Linux and macOS support [tasks](docs/tasks.md). On Linux, programs can also use multiple threads and start other programs. See [the host API](docs/language/host.md#what-is-built) for the features available on each target.

Faun has no general C interop or GPU support yet.

## Why not Faun

Faun gives you less control than C, Rust or Zig, on purpose. It has strong opinions about allocation, effects and concurrency, and there is no `unsafe`.

- You can't control memory layout or use intrinsics.
- You can't store a function in a data structure.
- Data can't contain cycles. Graphs have to use indices.
- Programs can only open files under the directory they run in.

Some programs that are easy to write in those languages need a different design in Faun.

Faun aims to be competitive with them, but it doesn't try to be the fastest.

## Working on Faun

With [just](https://just.systems) installed, `just check` runs the lints. `just test` runs the tests, and also needs:

- [cargo-nextest](https://nexte.st)
- [Wasmtime](https://wasmtime.dev)
- `sim65`, from [cc65](https://cc65.github.io)
- `python3` with the package `unicorn`
