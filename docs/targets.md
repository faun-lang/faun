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
- `where Consumes(Handle)` after a routine's type says that it consumes what it is
  passed of that type, which makes the type a
  [resource](language/effects.md#resources). Name the routine `close!`, or
  `release!` for an object of a system library that the program owns.
- `where Waits` says that it waits for the resource it is passed. The checker
  rejects [tasks](tasks.md) that run at once and call the same one with one
  resource.
- `where Waits(Until)` is for a function with a body. In a task, a call of it
  pauses the task with [the request](tasks.md#implementation) `Until`.
- The compiler can't check a signature against the target's code, so compare
  the two when you change either.

What a result means is Faun, in the target's `calls.fn`:

- **One function makes a handle of a result.** On Unix it also moves one numbered 0,
  1 or 2, which the system gives out where the program was started with a standard
  stream closed.
- **A code gets a named error once it was made to happen** on that target. Until
  then it is `Other`.
- **A number that is too large becomes one the system rejects,** and not one it
  reads as something else, such as the end of a file.
- **Look up the oldest system that has a flag.** An older one may ignore it.
- **Room for no bytes is never asked for,** since the empty list is read-only.
- **What decides without calling anything is a module that does not import
  `system`,** so that its examples run on every machine.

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

## Adding a function of a system library

On macOS and Windows a system library, such as one for graphics or sound, is a
dynamic library that the loader opens with the program. To call one more of its
functions:

1. **Declare the routine** in the target's `system.fn`, with
   [a signature](#a-routines-signature) of words, bytes and handles. An object the
   program owns is a type whose `release!` consumes it, as `Object` is on macOS.
2. **Add a line to the table of imports,** `import.rs`: the function and the library it
   is in. A library that is new to macOS's table also needs its path.
3. **Build the call** beside the target's other routines, and add it to `ROUTINES`.
   `builder.foreign` calls an import on macOS, and `call` on Windows:

   ```rust ignore
   fn invalidate(builder: &mut Builder, args: &[VReg]) -> VReg {
       builder.foreign(Import::CfFileDescriptorInvalidate, &[args[0]], &[])
   }
   ```

4. **Wrap it in Faun,** in a module that cannot pass it a wrong address, and export
   that module's types from `host.fn`.

An image imports only the functions its program calls, so a program that opens no
window loads no AppKit. What to check, since nothing else does:

- **The function returns soon,** and calls nothing of the program's. Where it needs a
  callback, pass it a function of the system's own, as the close button's action adds
  the button to an array that `events!` reads.
- **It is called as C calls it.** macOS's calls pass eight words and eight floats at
  most, and none to a function with variable arguments, which reads those from
  the stack. Windows's pass any number of words and no floats.
- **It exists on the oldest system the target supports.** The loader rejects a program
  that imports a function it cannot find.
- **Text ends in a zero byte** where the function reads to one.

**Linux has no such table.** A program there is one static file with no C library, and
the desktop's servers listen on sockets. A window is Wayland's protocol and sound
is PulseAudio's, each a Faun library over a connection the host opens. Only a graphics
driver has no protocol: it is a library that needs the C one
([the host API](language/host.md#open-questions)).

A level, such as x86-64-v3, is a target that differs only in the instructions
it may use. A program gives the same results at every level, and may run
faster at a higher one.

The shared tests of whole programs run on every target that can run them.
