# Targets

A target has two parts. A Rust crate turns machine IR into an executable. A
Faun package, `library/targets/<target>`, defines the `Host` that `main!` is
passed, and so what a program can do there.

## The Faun package

Two modules are enough to run a program. `system.fn` declares the target's
routines, as definitions without a body:

```ruby ignore
export {write!, exit!}

write! : (Nat, List(U8)) => Nat
exit! : U8 => []
```

`host.fn` is the root module. Programs import its exports from `faun.host`,
and its `start!` runs the program:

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

This program then runs. A test takes the three files from this page and builds
them:

```ruby ignore
main!(host) -> (
  host.println!("hello from ${40 + 2}")
  host.exit!(0)
)
```

To add more, copy the features that your target can support from a target that
has them.

- A routine performs one platform operation: a system call, a memory access,
  an import or a hook. Write loops, parsing and checks in Faun.
- `system.fn` declares every routine that the package uses. Only a target's
  package may leave a definition without a body.
- Don't export a routine that a program could misuse. If a routine takes an
  address, for example, only the package may call it, through a function that
  can't pass a wrong address.
- Keep only the code that creates, contains or closes a handle in the target's
  package. Put the rest in a library, like the
  [poller](../examples/libraries/poller/README.md).
- `targets/shared` has the types and functions that hosts share. It can't
  import a target's routines, so each target that needs a module over them,
  such as `streams.fn`, has a copy. A test checks that the copies agree. There
  are two versions of `streams.fn`, because only the hosts with a network can
  watch standard input.
- If two hosts have the same method, it must have the same type on both. The
  modules in `src/cli/tests/host-surface` call each shared method and give its
  type. A test checks that each module compiles for the targets that have its
  methods, and for no others. Give a feature that only one host has a type of
  its own. If a program uses it on another target, the error then names that
  type.
- The hosts share [one reference](../library/README.md#documentation). A
  definition or a paragraph of a comment that is the same on several hosts
  appears once, and one that isn't on every host is marked with its targets.
  So describe the same behaviour in the same words, and put anything specific
  to one target in its own paragraph.

## A routine's signature

The compiler gets the calling convention of a routine from its signature:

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

- If a routine returns bytes, its last parameter is the number of bytes that
  there is room for. The target is passed the address of the room before that
  number. It returns how many bytes it filled, or a larger number than there
  was room for if it failed. If the parameter before the size is a
  `List(U8)`, the room comes directly after the bytes of that list. So
  `read! : (Handle, List(U8), Nat) => (List(U8), Nat)` appends to the list it
  is passed, and returns a new one if you pass `[]`.
- A list of `U16`, `U32` or `U64` that a routine reads stores each number at
  the width of its type, least significant byte first. The compiler may store
  small numbers more narrowly in a list that no routine reads.
- The name of a routine that reads anything from outside the program must end
  in `!`. That includes the arguments and the clock. The compiler may move,
  repeat or drop a call to a routine without the `!`.
- `close!` and `release!` consume the value they are passed, which makes its
  type a [resource](language/effects.md#resources). Use `release!` for an
  object of a system library that the program owns.
- The compiler can't check a signature against the target's code, so compare
  the two when you change either.

## The Rust crate

Implement `faun_machine::targets::Target`. A name, a word size, `provides` and
`emit` are required, and the other methods have defaults that you can
override. Register the target in the CLI.

The compiler checks that a program uses only what your target supports before it
calls `emit`. `emit` returns an error if the image is too large for the board.

- List the routines in one table, each with its name and the function that
  generates its code. `provides` looks names up in the table, and a test
  checks the table against `system.fn`.
- Use the selected instructions or the table to decide what else an image
  needs, and never the name of a routine. For example, the start of a program
  saves the arguments only if a selected instruction reads them, and a Windows
  image imports only the functions that its instructions call.
- A target requests memory from the system or owns all of it
  ([memory](memory.md#the-heap)).
- On macOS and Windows, a routine can call a function of a system library. The
  image imports the function, the loader writes its address to a table, and
  the routine calls that address with the platform's C convention.
- A target with ordinary registers can use the register allocator in
  `regalloc`. It then builds its routines during instruction selection, from
  the same instructions as the rest of the program. WebAssembly and the 6502
  don't use `regalloc`.

A level, such as x86-64-v3, is a target that differs only in the instructions
it may use. A program gives the same results at every level, and may run
faster at a higher one.

The shared tests of whole programs run on every target that can run them.
