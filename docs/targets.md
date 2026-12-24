# Targets

A target is two things: a Rust crate that turns machine IR into an
executable, and a Faun package, `library/targets/<target>`, that says what a
program can do there.

## The Faun package

Two modules are enough to run a program. `system.fn` declares the target's
routines, as definitions without a body:

```ruby ignore
export {write!, exit!}

write! : (Nat, List(U8)) => Nat
exit! : U8 => []
```

`host.fn` is the root. What it exports is `faun.host`, and its `start!` runs
the program:

```ruby ignore
package {}

import system {write!, exit!: system_exit!}

export {Host}

start! : (Host => []) => []
start!(main!) -> main!(Host)

Host : [Host].(
  println! : (Host, Str) => {}
  println!(_, text) -> (
    write!(1, "${text}\n".to_utf8())
    {}
  )

  exit! : (Host, U8) => []
  exit!(_, status) -> system_exit!(status)
)
```

With those, this program runs. A test builds it from this page:

```ruby ignore
main!(host) -> (
  host.println!("hello from ${40 + 2}")
  host.exit!(0)
)
```

From there, copy what the target can support from a target that has it.

- **A routine is one platform operation:** a system call, a memory access,
  an import or a hook. Loops, parsing and checks are Faun, written once.
- **`system.fn` holds exactly the routines,** and only a target's package
  may leave a definition without a body.
- **What could be misused is not exported.** A routine that takes an address
  is called only by the package, through a function that cannot pass a wrong
  one.
- **A target keeps only what creates, contains or closes a handle.** The
  rest is a library, as the
  [poller](../examples/libraries/poller/README.md) is.
- **`targets/shared` has the types hosts share.** It cannot import a
  target's routines, so a thin module over them, such as `streams.fn`, is
  copied to each target. A test checks that the copies agree.
- **What two hosts share has one type on both.**
  `src/cli/tests/host-surface` writes the shared types down, and a test
  checks each target against them. What only one host has is a type of its
  own, so a program using it elsewhere is rejected by that type's name.
- **The hosts have [one reference](../library/README.md#documentation).** It
  shows once what is the same on several, down to a paragraph of a comment,
  and says where the rest is. So say the same thing in the same words, and
  what only one target does in a paragraph of its own.

## A routine's signature

The compiler reads how to call a routine off its signature:

| In the signature              | The target is passed, or returns                 |
| ----------------------------- | ------------------------------------------------ |
| `Nat`, `U8`, or a type of one | a word                                           |
| `U64`, where a word is less   | 64 bits, as words from the least significant     |
| `List(U8)`                    | an address and a length                          |
| `List(U16)`, `U32` or `U64`   | an address and how many bytes they span          |
| `List(List(U8))`              | at most 64 address and length pairs, and a count |
| `{}`                          | nothing                                          |
| a result of `[]`              | it does not return                               |
| a result of `(List(U8), Nat)` | room to fill, as below                           |

- **A routine that returns bytes** takes the size of its room as its last
  parameter. The target is passed the room's address before that size, and
  returns how many bytes it filled, or a number above the room for an error.
  If the parameter before the size is a `List(U8)`, the room is what follows
  those bytes: `read! : (Handle, List(U8), Nat) => (List(U8), Nat)` reads
  onto a list, and `[]` reads a fresh one.
- **A list of `U16`, `U32` or `U64` that a routine reads** holds each number
  at its type's width, least significant byte first. A list no routine reads
  may hold small numbers narrower.
- **Whatever reads from outside the program ends in `!`,** the arguments and
  the clock included. The compiler may move, repeat or drop a call without
  one.
- **`close!` and `release!` consume what they are passed,** which makes that
  type a [resource](language/effects.md#resources). Use `release!` for an
  object of a system library that the program owns.
- **Nothing checks a signature against the target's code.** Read both
  together.

## The Rust crate

Implement `faun_machine::targets::Target`: a name, a word size, `provides`,
`emit`, and overrides for what differs. Register the target in the CLI.

- **One table lists the routines,** each a name and a function that performs
  it with the target's code generator. `provides` reads the table, and a
  test checks it against `system.fn`.
- **What an image needs is read from the instructions or the table,** never
  from a routine's name: the start keeps the arguments, or Windows imports a
  function, because something selected needs it.
- **A target requests memory or owns it** ([memory](memory.md#the-heap)).
- **A function of a system library is an import.** On macOS and Windows a
  routine calls it by its address in a table the loader fills, with the
  platform's C convention.
- **`regalloc` is a library.** A target with ordinary registers builds its
  routines during selection from the same instructions as everything else.
  WebAssembly and the 6502 do not use it.

A level, such as x86-64-v3, is a target that differs only in its
instructions. It changes speed, never results.

The shared tests of whole programs run on every target that can run them.
