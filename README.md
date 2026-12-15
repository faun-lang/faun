# Faun

[![Website](https://img.shields.io/badge/website-faun--lang.org-2f6f5e)](https://faun-lang.org)
[![Guide](https://img.shields.io/badge/guide-tutorial-2f6f5e)](https://faun-lang.org/guide/)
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
  # Builds a perfect tree of the given depth.
  new(0) -> Leaf
  new(depth) -> Node(new(depth - 1), new(depth - 1))

  # Returns the number of nodes in the tree.
  len(Leaf) -> 1
  len(Node(left, right)) -> 1 + len(left) + len(right)
)
```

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

## Why Faun

A big motivator is designing it to be read first: easy to read, understand and interpret. It does not try to be maximally expressive.

- You keep higher-level abstractions than other languages allow, without paying a performance penalty.
- An extremely small surface area to learn.
- You get specialization over ownership. When writing an API you don't have to decide whether to return something through an out parameter, by value or as a temporary internal reference. You don't think about lifetimes, and you don't fight a borrow checker.
- Concise, easy-to-read code.
- It's more declarative.

The language does a good job of being small. Having few ways to spell things also gives the compiler more chances to optimize, since there are fewer alternative spellings to optimize.

Today I'm happy to recommend Faun as a great low-stakes language for scripts: the things you'd use Bash or Python for, built as single binaries that run anywhere, when you use dependencies and want capability safety, and when you need the extra speed. I think it's also usable for simple web servers and numerical processing.

I wrote C++, Rust and Python for 10 years. I wanted a language that was more declarative and let the compiler figure it out. Overspecifying implementation details often just adds constraints on how the compiler can optimize. The more abstractly you can define what you want to compute, the more freedom the compiler has in how to compute it.

I want to return a value from a function, or pass a parameter, without thinking about who owns it or who should clean it up. There's often a correct answer, and I'd rather write the more ergonomic API and have the compiler implement it for me.

## Why not Faun

I started designing this language in April 2026. It's fresh, and it has changed a lot in that time.

Some things that don't exist today but that I'd like to exist soon:

- Mature networking libraries
- Multithreading
- Bindings and effects for graphics and GPU work

A subset of valid criticism of the language:

- It has functional semantics but tries to compete in systems programming. Systems programmers won't like that it can be harder to tell how memory is laid out, or how and whether something is optimized. It may not expose the low-level control they need on some targets.
- There's no FFI, and no plan for one. You can't use bindings to existing software, which rules it out in many domains.
- You have to spell a program the right way for the compiler to optimize it. Get it wrong and performance suffers, so you have to profile or rely on tooling to check.
- It optimizes hard for the common path, the likely spelling. If you need extreme control over how code executes, or want to call intrinsics, it's not a good fit.
- You don't get control over, or visibility into, how data is laid out in memory. That freedom is a huge part of what enables Faun's optimizations.

I'm testing how well the abstractions generalize to low-level embedded platforms like Arduino, the 6502 and the NES. Faun probably won't gain a foothold there, but it's a neat demonstration of its generality.

## Roadmap

- Tooling: language server, formatter, linter, debugger
- A better graphics API

This README is 100% human authored.
