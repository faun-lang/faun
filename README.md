# Faun

[![Website](https://img.shields.io/badge/website-faun--lang.org-2f6f5e)](https://faun-lang.org)
[![Language reference](https://img.shields.io/badge/docs-language_reference-35577d)](docs/README.md)
[![Standard library](https://img.shields.io/badge/docs-standard_library-35577d)](https://faun-lang.org/std/)
[![Examples](https://img.shields.io/badge/examples-everyday_programs-7a4f2f)](https://faun-lang.org/examples/)
[![Benchmarks](https://img.shields.io/badge/benchmarks-vs_C,_Rust,_Go-7a4f2f)](https://faun-lang.github.io/benchmarks/)
[![Check](https://github.com/faun-lang/faun/actions/workflows/check.yml/badge.svg)](https://github.com/faun-lang/faun/actions/workflows/check.yml)
[![License: 0BSD](https://img.shields.io/badge/license-0BSD-555)](LICENSE)

A small, functional, statically typed language with explicit effects and value semantics.

Faun aims for the speed and memory use of C++ and Rust, with less code to write and fewer concepts to learn.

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
    len(Leaf) -> 1
    len(Node(left, right)) -> 1 + len(left) + len(right)
    expect Tree.new(3).len() == 15
)

main!(host) -> (  # host exposes effects of target
    depth = host.args!().get(1)
        .and_then(Nat.from_utf8)
        .ok_or(10)

    tree = Tree.new(depth)
    host.println!("Depth ${depth}: ${tree.len()} nodes")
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

Faun never builds the tree: its compiler shares the two equal subtrees and fuses building with counting, so it adds up the count in 24 steps, while C, C++ and Rust allocate and walk every node ([the program in every language](https://faun-lang.github.io/benchmarks/everyday/perfect-tree/)). Where every language must build the tree, as in [invert-tree](https://faun-lang.github.io/benchmarks/everyday/invert-tree/), Faun takes 196 ms against 217 ms for C, 259 ms for C++ and 341 ms for Rust, all at about 270 MB.

See more [examples](https://faun-lang.org/examples/) and how they compare in the [benchmarks](https://faun-lang.github.io/benchmarks/).

## Features

- Competitive performance with C, C++ and Rust ([benchmarks](https://faun-lang.github.io/benchmarks/))
- Fast builds: hello world compiles in about 15 ms
- Small, statically linked binaries. Hello world is 225 bytes on Linux.
- Programs are short and read well
- A wide range of targets: x86-64 (Linux, Windows), AArch64 (macOS), wasm32, ARMv6-M (Arduino) and the 6502 (NES)
- Generics and structural polymorphism
- Records, tuples, tags (algebraic data types) and pattern matching
- Static types with optional type signatures
- Ergonomic error handling: error types unify
- Effectful functions modeled in the type system
- Capabilities: give libraries only what they need

## Anti-features

- No pointers, references or lifetime annotations
- No tracing garbage collector or manual memory management
- No nulls, exceptions or panics[^exits]
- No observable mutation, no global state
- No dynamic dispatch, traits[^bounds], vtables or inheritance
- No macros or runtime reflection
- No dependent types, subtyping or higher-kinded types
- No dependency on LLVM or libc

[^exits]: A program that runs out of memory exits with status 2, and one that overflows its stack exits with status 3.

[^bounds]: A generic function can ask for an operation with a structural bound, such as `where a.cmp : (a, a) -> Order`. Nothing declares that a type implements it.

How do I do X without this feature? See the FAQ.

## Unique features

- Host effects and capabilities, which guard against supply chain attacks
- The module system
- Inductive types defined in the standard library: the compiler blesses no primitive types
- Ergonomic pattern matching
- A core IR of five forms that the whole language squeezes into
- _Really_ cool data layout optimizations

Read more in the [language reference](docs/README.md).

## Install

```sh
git clone https://github.com/faun-lang/faun
cd faun
cargo install --locked --path crates/cli
```

## Usage

```ruby
main!(host) -> (
  host.println!("Hello, world!")
  host.exit!(0)
)
```

```sh
faun run examples/hello.fn      # build and run
faun build examples/hello.fn    # build a binary
faun test examples/squares.fn   # run the expectations
```

On x86-64, programs are built for x86-64-v3, which Intel's processors have from Haswell (2013) and AMD's from Excavator (2015). For an older processor, or a budget Pentium, Celeron or Atom without AVX2, build with `--level x86-64-v1`. A level changes only speed, never what a program computes.

## Why Faun

I want code that's easy to read, and a compiler that figures out how to make it fast. I wrote C++, Rust and Python for 10 years, and too often I was spelling out implementation details that only tied the compiler's hands.

- Keep high-level abstractions without paying for them
- A small language with few ways to spell things, which also leaves fewer spellings to optimize
- No ownership decisions. Return a value or pass a parameter, and the compiler works out who owns it. No lifetimes, no borrow checker, no choosing between out parameters, values and references.
- Declarative, concise code

Today it's a good fit for scripts, the things you'd use Bash or Python for, when you want a single fast binary and capability-safe dependencies. Simple web servers and numerical work should be fine too.

## Why not Faun

It's young. I started designing it in April 2026, and it has changed a lot since.

Missing for now: mature networking libraries, multithreading, and graphics and GPU bindings.

Fair criticism:

- Functional semantics in systems territory. It's harder to tell how memory is laid out or whether something was optimized, and you don't get low-level control.
- Performance depends on spelling things the way the compiler expects. Get it wrong and you'll need to profile.
- If you need intrinsics or exact control over execution and data layout, look elsewhere. Giving up that control is what buys Faun its optimizations.

The Arduino, 6502 and NES targets test how far the abstractions generalize. They aren't a bid for those platforms.

## Roadmap

- Tooling: language server, formatter, linter, debugger
- A better graphics API

This README is 100% human authored.
