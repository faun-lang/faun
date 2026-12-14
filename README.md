# Faun

Faun is an experimental, compiled functional language. The goal is C-like
performance with a small language, immutable values, and no source-level
memory management.

[Website](https://faun-lang.org) · [Standard library](https://faun-lang.org/std/) ·
[Benchmarks](https://faun-lang.github.io/benchmarks/)

## Try Faun

From a checkout, use [rustup](https://rustup.rs/) and a C compiler.
Cargo picks up the [pinned toolchain](rust-toolchain.toml).

```sh
cargo run --locked -- run examples/hello.fn
cargo run --locked -- test examples/squares.fn
```

The first command prints `Hello, world!`. The second runs five expectations.
To install the compiler on your Cargo path, run

```sh
cargo install --locked --path crates/cli
faun run examples/hello.fn
```

The compiler includes the [standard library](std/README.md). See
[targets](#targets) for supported hosts.

To see how the compiler represents values, passes arguments and reuses
storage, run `report`. To see the facts behind those decisions alongside
the optimized [Barb code](docs/compiler/architecture.md), use `emit barb`.

```sh
faun report examples/squares.fn
faun emit barb examples/squares.fn --facts
```

## What stands out

- **Inferred types and structural records.** Signatures are optional. A
  function can ask for the fields it needs without naming a record type.
- **Pure code, explicit effects.** Pattern matches must cover every case.
  Names ending in `!` mark effects. Programs get their I/O capabilities from
  the host, and the compiler checks that resources such as open files are
  neither dropped nor used after closing.
- **Immutable values, reusable storage.** Reference counting tracks ownership.
  The compiler can reuse storage in place when nothing else can observe the
  change, without a tracing garbage collector.

## When it isn't a good fit

Faun is unfinished. There is no FFI, stable binary interface, or concurrency
model. You can pass known functions and call-site lambdas, but can't store or
return functions as values. Exhaustive matching doesn't guarantee recursion
will terminate.

## Examples

**Match on a record.** The `*` lets callers supply extra fields.

```ruby
display_name : {name: Str, *} -> Str
display_name({name: "", *}) -> "anonymous"
display_name({name, *}) -> name

expect display_name({name: "Ada", age: 36}) == "Ada"
expect display_name({name: ""}) == "anonymous"
```

**Pass only the capability you need.** `greet!` gets stdout, not the whole
host.

```ruby
greet!(stdout) -> stdout.write!("Hello, world!\n".to_utf8())

main!(host) -> (
  greet!(host.stdout)
  host.exit!(0)
)
```

## Targets

The default target is native on x86-64 Linux, x86-64 Windows and Apple Silicon
macOS. For other hosts, choose `--target wasm32-wasi` or `--target mos6502-sim65`;
`nix develop .#test` includes their runners.

On x86-64, `--level` picks the psABI level an image may assume:
`x86-64-v1`, the default, which every x86-64 processor runs, up to
`x86-64-v4`, or `native` for the highest this machine has. A level changes
how fast a program runs, never what it computes; today `x86-64-v2` adds
`popcnt` and `x86-64-v3` makes `fma` one instruction. An image runs only on
processors that have its level.

`--target x86_64-windows` builds an `.exe` on any of them. The flake's
`windows` shell has Wine, which `faun run` opens it in.

`--target mos6502-nes` builds a Nintendo Entertainment System cartridge.
The flake's `nes` shell has an emulator, Mesen, which `faun run` opens the
cartridge in; [brick breaker](examples/nes/bricks/main.fn)
is the example to start from:

```sh
nix develop .#nes --command cargo run --release -- \
  run --target mos6502-nes examples/nes/bricks/main.fn
```

`--target armv6m-mkr1010` builds for an Arduino MKR WiFi 1010, a
microcontroller board with no operating system. Its
[README](crates/targets/armv6m-mkr1010/README.md) says how to load
[blink](examples/mkr1010/blink.fn).

[Language notes](docs/README.md) · [Standard library](std/README.md) ·
[More examples](examples) · [Example libraries](examples/libraries) · [Helix highlighting](editors/tree-sitter-faun/README.md)

[0BSD](LICENSE), except where a separate license is noted.
