# Faun

Faun is a small functional language that compiles straight to machine code.
Values never change, and there are no loops, pointers, exceptions or garbage
collector. The compiler's job is to turn that into jumps and writes in place.
The project is an experiment in how much a language can leave out and still
run close to C.

Faun is three months old and one person's work. The syntax still changes most
weeks, nothing has been released, and it cannot call C or use a second core.
Read [what is missing](#what-is-missing) before building anything on it.

```ruby
# Price an order line such as "apple 3".

unit_price : Str -> Result(Nat, [UnknownItem(Str)])
unit_price("apple") -> Ok(50)
unit_price("cherry") -> Ok(200)
unit_price(item) -> Err(UnknownItem(item))

price : Str -> Result(Nat, _)
price(line) -> (
  line.split(" ") is [item, count] else return Err(Malformed)
  each = unit_price(item)?
  count = Nat.from_str(count).err_as(NotANumber)?
  Ok(each * count)
)

expect price("apple 3") == Ok(150)
expect price("durian 1") == Err(UnknownItem("durian"))
expect price("apple") == Err(Malformed)
```

`faun test` runs the `expect` lines. The `_` in `price`'s signature leaves the
error type to the compiler, which infers the three ways the body can fail:
`Malformed`, `NotANumber` and `UnknownItem(Str)`. No declaration lists them.
A caller that matches on the result and handles only two of them is rejected:

```text
error: this `is` does not handle every constructor of `Result`
  --> price.fn:20:18
   |
20 | explain(line) -> price(line) is (
   |                  ^^^^^^^^^^^ no arm matches `Err(NotANumber)`
   |
   = help: add an arm for it, or a catch-all: `_ then …`
```

## What is different

### Values don't change, but storage is reused

```ruby
# How often each byte value occurs.
tally : (List(U8), List(Nat)) -> List(Nat)
tally([], counts) -> counts
tally([byte, *rest], counts) -> tally(rest, counts.update(byte.to_nat(), |n| n + 1))

expect tally("abca".to_utf8(), List.repeat(0, 256)).get('a') == Ok(2)
```

`update` returns a new list and `tally` calls itself once for each byte. As
compiled, the call is a jump and the new count is written into the list's own
buffer, because reference counting shows that nothing else can see the old
list. Counting the bytes of a megabyte of input takes 53 million instructions.

The cost is that speed depends on ownership the source doesn't show. Give
`tally` a third parameter that carries the previous `counts` along, so two
lists are live at once, and every step copies all 256 counts. The same
megabyte then takes 11.7 billion instructions. The program prints the same
result either way.

### Effects are named and passed in

A name ending in `!` may do input and output. Any other function is pure, and
the compiler rejects one that calls an effect. There is no global `print`:
`main!` is passed a `Host`, and passes each function the part of it that the
function needs.

```ruby
import std.host {Files, Mode.*}

# Passed `Files`, this can open files. It cannot print: it has no stdout.
line_count! : (Files, Str) => Result(Nat, _)
line_count!(files, path) -> (
  file = files.open!(path, Read)?
  reading = file.lines!()
  _ = file.close!()
  lines = reading?
  Ok(lines.len())
)

main!(host) -> (
  path = host.args.get(1).ok_or("")
  line_count!(host.files, path) is Ok(n) else return host.exit!(1)
  host.println!("${n} lines in ${path}")
  host.exit!(0)
)
```

An open file must be closed or returned on every path. Delete the `close!`
line and the program no longer compiles:

```text
error: `line_count!` does not consume or return the `File` from `Files.open!` on every path
 --> count.fn:6:10
  |
6 |   file = files.open!(path, Read)?
  |          ^^^^^^^^^^^^^^^^^^^^^^^ this `File` is created here
...
8 |   lines = reading?
  |           -------- not consumed before this `?` returns early
  |
  = help: bind the result, consume the `File`, then apply `?` to the result
```

### Every operation returns a value

There are no exceptions and no panics. A lookup that can miss returns a
`Result`. A match must cover every case. A number is an arbitrary-precision
`Nat` or `Int` unless you ask for a `U8`, `U16`, `U32` or `U64`, which wrap.
Dividing by zero returns zero.

A program can still stop early in three ways. It exits with status 2 when it
runs out of memory and status 3 when its stack overflows, and nothing checks
that a recursion ends.

### The compiler writes the executable itself

Faun uses neither LLVM nor libc. The compiler is about 170,000 lines of Rust,
tests included, and its backends emit the image directly. Hello world is a
225-byte static executable on x86-64 Linux and a 259-byte WebAssembly module.

The targets are x86-64 Linux and Windows, Apple Silicon macOS, wasm32 WASI,
the 6502 (under a simulator, and as a Nintendo Entertainment System
cartridge), and one Arduino board, the MKR WiFi 1010. `--target` chooses one
from any host. The examples include a
[brick breaker for the NES](crates/frontend/examples/nes/bricks/main.fn).

## How fast it is

On x86-64 Linux, the 20 programs of the repository's benchmark suite run 1.64
times the instructions of the same programs in C built with `gcc -O3`, by
geometric mean. Six run at most 1.1 times C's instructions. The worst, a
gzip compressor, runs 3.7 times. `just standings` measures this and writes
[ratchet/standings.md](ratchet/standings.md), and [RATCHET.md](RATCHET.md)
describes the method.

Instructions are not seconds, and the compiler has been tuned on that suite.
The [examples repository](https://github.com/faun-lang/examples) times 25
other programs beside C, Rust and Go. By geometric mean Faun takes 2.75
times as long as the fastest of the four, where C takes 1.19. Faun's worst
there is 17 times, and on several programs it uses hundreds of megabytes
where C uses three.

The other targets are further behind. On wasm32 the suite runs 12.7 times C's
fuel, and programs that use floats run over a thousand times C's.

## What it leaves out

Each of these is a decision. [Anti-features](notes/anti-features.md) has the
whole list, with the reason for each.

- No mutation, and no loops, `break` or `continue`. A name can be bound
  again, and iteration is recursion, a fold or a list method.
- No exceptions, no panics and no null.
- No pointers, references, borrow syntax or lifetime annotations. No tracing
  garbage collector and no manual memory management.
- No first-class functions. A function can be passed into a call. It cannot
  be stored in data, bound to a name or returned, and there is no currying.
- No traits or typeclasses, no inheritance, no subtyping and no implicit
  conversions.
- No macros and no reflection.
- No global state. Code that was not passed a capability cannot do I/O.
- No separate compilation. A program is compiled whole, from source.

## What is missing

These are gaps. Some will be filled and some are undecided.

- Stability. There are no releases and no specification. Programs written
  this month are likely to need changes next month.
- A way to call C, or any other language. A program can use what its
  target's host provides: arguments, the standard streams and files
  everywhere, and a clock, random numbers and sockets on an operating
  system.
- Concurrency. There are no threads and no async.
- Stored function values. A table of handlers has to be a tag and a match.
- Tools. There is no formatter, language server, debugger or package
  registry. A dependency is a path or a URL. Syntax highlighting exists for
  Helix.
- Documentation. The notes explain the design to someone who already
  programs. Nothing yet teaches the language from the start, so Faun is a
  poor first language today.
- Linux on ARM and macOS on Intel.

If you need any of these now, Faun is the wrong choice.
[Roc](https://www.roc-lang.org) and [Koka](https://koka-lang.github.io) are
functional languages that also reuse storage in place, and both are further
along.

## Try it

You need a checkout, the Rust toolchain that
[rust-toolchain.toml](rust-toolchain.toml) pins, and a C compiler.
`nix develop` provides all of it, with the runners for the other targets.

```sh
git clone https://github.com/faun-lang/faun
cd faun
cargo build --release
```

Save the first example as `price.fn` and the file example as `count.fn`:

```sh
./target/release/faun test price.fn
./target/release/faun run count.fn price.fn
./target/release/faun build -o count count.fn
./target/release/faun run --target wasm32-wasi count.fn price.fn
```

With Nix you can skip the checkout: `nix run github:faun-lang/faun -- test
price.fn`. The first use builds the compiler and runs its own tests, which
takes several minutes.

`faun --help` lists the other commands. The targets are `x86_64-linux`,
`x86_64-windows`, `aarch64-macos`, `wasm32-wasi`, `mos6502-sim65`,
`mos6502-nes` and `armv6m-mkr1010`. `faun run` needs a runner for a target
that is not the host: wasmtime, sim65, Wine from the flake's `windows` shell,
or the Mesen emulator from its `nes` shell. The MKR WiFi 1010's
[README](crates/targets/armv6m-mkr1010/README.md) says how to load a program
onto the board.

## Further reading

What exists:

- [Notes](notes/README.md): the design, one topic to a note, each with the
  reasons and the alternatives that were rejected.
- [Standard library](crates/frontend/std/README.md): what `std` exports.
- [Examples](crates/frontend/examples) and
  [example libraries](crates/frontend/examples/libraries): JSON, regular
  expressions, gzip, PNG, chess and others, all in Faun.
- [Faun beside C, Rust and Go](https://faun-lang.github.io/examples/): the
  same programs in each language, with timings.
- [Helix highlighting](editors/tree-sitter-faun/README.md).

Not written yet:

- A tutorial, for someone who has not seen the language.
- Documentation of the language and the standard library, by topic.
- A specification.

## License

[0BSD](LICENSE), except where a separate license is noted.
