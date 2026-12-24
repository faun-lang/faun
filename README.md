# Faun

[![Website](https://img.shields.io/badge/website-faun--lang.org-2f6f5e)](https://faun-lang.org)
[![Tutorial](https://img.shields.io/badge/docs-tutorial-35577d)](https://faun-lang.org/tutorial/)
[![Specification](https://img.shields.io/badge/docs-specification-35577d)](https://faun-lang.org/spec/)
[![Standard library](https://img.shields.io/badge/docs-standard_library-35577d)](https://faun-lang.org/library/)
[![Examples](https://img.shields.io/badge/examples-everyday_programs-7a4f2f)](https://faun-lang.org/examples/)
[![Benchmarks](https://img.shields.io/badge/benchmarks-vs_C,_Rust,_Go-7a4f2f)](https://faun-lang.github.io/benchmarks/)
[![Check](https://github.com/faun-lang/faun/actions/workflows/check.yml/badge.svg)](https://github.com/faun-lang/faun/actions/workflows/check.yml)
[![License: 0BSD](https://img.shields.io/badge/license-0BSD-555)](LICENSE)

Faun is a small, functional, statically typed language that compiles to native code. Values are immutable, and a function that does input or output has a name ending in `!`. This repository has the compiler and the standard library.

Faun explores whether a sufficiently simple language can make a sufficiently smart compiler practical. It aims to outperform C++ and Rust in speed and memory usage, with less code to write and fewer concepts to learn.

```ruby
Tree : [Leaf, Node(Tree, Tree)].(
  # Derive structural equality.
  equals : (Tree, Tree) -> Bool

  # Build a perfect binary tree of the given depth.
  new : Nat -> Tree  # optional type signature
  new(0) -> Leaf
  new(depth) -> Node(new(depth - 1), new(depth - 1))
  expect Tree.new(1) == Node(Leaf, Leaf)  # doctest

  # Count all nodes, including leaves.
  size(Leaf) -> 1
  size(Node(left, right)) -> 1 + size(left) + size(right)
  expect Tree.new(3).size() == 15
)

main!(host) -> (  # host exposes effects of target
  depth = host.args!().get(1)
    .try_map(Nat.from_utf8)
    .ok_or(10)

  tree = Tree.new(depth)
  host.println!("Depth ${depth}: ${tree.size()} nodes")
  host.exit!(0)
)
```

At depth 24, a tree of 33,554,431 nodes:

| Language | Time    | Memory |
| -------- | ------- | ------ |
| C        | 296 ms  | 539 MB |
| C++      | 356 ms  | 541 MB |
| Rust     | 446 ms  | 539 MB |
| Faun     | 0.06 ms | 57 kB  |

Faun never builds the tree. The compiler fuses building with counting, and counts the two equal subtrees once, so the program takes 24 steps. In the [json](https://faun-lang.github.io/benchmarks/programs/json/) benchmark, which parses a document and totals what it holds, Faun takes 299 ms, C++ 566 ms, Rust 708 ms and C 711 ms.

There are more [examples](https://faun-lang.org/examples/), and [benchmarks](https://faun-lang.github.io/benchmarks/) against other languages.

## Why Faun

A lot of C++ and Rust is about where values live: who owns them, what is borrowed, which parameter to write the result into. In Faun you return a value or pass a parameter, and the compiler works out the rest. Values are immutable, and updated in place when nothing else is using them.

High-level code stays fast. `costs.map(|c| c * 2).keep_if(|c| c > 10).sum()` compiles to one loop and builds no lists.

A library can only use the effects you pass to it. Give it `stdout` and it can print, but it can't read your files or open a connection.

Faun is a good fit for command-line tools and the scripts you'd write in Python, when you want a single fast binary. Simple web servers and numerical code work too.

## Why not Faun

It's young. Design began in April 2026, and the language still changes.

There is no multithreading, C interop or GPU support yet, and the networking libraries are basic.

It's harder than in C to tell how memory is laid out, or whether something was optimized. When the compiler misses an optimization, you'll need a profiler to find out. If you want intrinsics or exact control over data layout, use C, Rust or Zig.

## Features

- Full type inference, generics and structural polymorphism
- Records, tuples and tags (ADTs) with exhaustive pattern matching
- Error types that are inferred and combined for you
- Pure functions by default, with effects in a function's type
- Integers of any size, stored in a machine word when they fit
- Numbers, lists and strings written in Faun, in the [standard library](https://faun-lang.org/library/)
- Compile times under 200 ms for every benchmark
- Small binaries. On Linux they are static, and hello world is under 250 bytes.
- Its own code generator, without LLVM
- Builds for x86-64 Linux and Windows, Arm macOS and WebAssembly from any machine, and as experiments for the 6502, the NES and an Arduino

Faun has no loops, null, exceptions, macros, traits, inheritance, global state or tracing garbage collector. [What Faun leaves out](docs/README.md#what-faun-leaves-out) says what to write instead.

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

Programs need AVX2 by default. For an older x86-64 processor, build with `--level x86-64-v1`.

Next, read the [tutorial](https://faun-lang.org/tutorial/). The [specification](https://faun-lang.org/spec/) states the rules, and [the notes](docs/README.md) give the reasons for them.

## Working on Faun

With [just](https://just.systems) installed, `just check` runs the lints. `just test` runs the tests, and also needs:

- [cargo-nextest](https://nexte.st)
- [Wasmtime](https://wasmtime.dev)
- `sim65`, from [cc65](https://cc65.github.io)
- `gzip`
- `python3` with the package `unicorn`

## Roadmap

- Environment variables, name lookup and starting other programs
- A debugger
- A better graphics API
