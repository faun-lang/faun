# Thoughts on effects

faun has a nice abstraction over host effects

```ruby ignore
main! : Host => []
main!(host) -> ...
```

- main!(host) is the root of all effects. environmental authority enters through host. there aren't any ambient globals. you have to pass host to call an effect
- `Host` is a nominal unforgeable type supplied by the target. No special notion of capabilities. its not an extra feature in the language. just possession of a nominal type with a private constructor
- Host can be subdivided into narrower components such as filesystem, network, stdin/stdout, GPU, GPIO, etc. This lets you give a library a subset of functionality e.g. only file I/O.
- What a program starts with, like `args`, is pure and read from `Host` as a field is, though `Host` holds nothing: the host asks the system for it
- Host APIs are defined by target, and statically structural. A program uses whatever host interfaces it requires, without naming or dispatching on the target
- If a target cannot provide an operation with the required semantics, it omits that operation. Compatibility checked at compile time
- Targets can expose extra functionality, e.g. NES hardware, or microcontroller GPIO. Programs using those interfaces can only compile on compatible targets
- What hosts share has one type on every host that has it, in tiers: the streams and files every host has, the generator and the monotonic clock a host with an operating system adds, and sockets with the poller. `crates/cli/tests/host-surface/` spells out each tier, every method's type written, and each target checks the tiers it implements and rejects the rest, so a host drifting from the others fails a test rather than a program that ran elsewhere
- An extra is a type of its own a host alone can make, such as a file watcher, rather than a method or an option added to a shared type: nothing shared changes when one host gains something, and a program reaching for it on another host is rejected naming exactly what is missing
- Effectful host operations are explicit `!` calls. No host operation, cleanup callback, constructor/destructor, or other observable effect runs implicitly
- Host modules can define opaque resource types for identify bearing external state, e.g. files, sockets, OS handles, Vulkan buffers, command buffers, Metal objects, etc.
- Resources are unforgeable and linear. they cannot be copied or silently dropped. an effect can either borrow or consume them.
- Borrow is the cheap / default contract. Consumption is exceptional.
- Borrow/consume behavior is inferred, as Ori does, rather than written in signatures: a
  parameter only looked at on every path is lent, one consumed or returned on every path is
  taken, and paths that disagree are rejected (`crates/frontend/src/linearity.rs`). The one
  written fact is the target's: a routine declared as consuming its first argument
  (`close!`) makes that argument's type a resource: `Handle`, and so everything
  holding one, such as a `File`. It remains part of the API contract;
  an optional `consume` checked against the inferred contract is the way to make it visible.
- Resource mutation inside the host implementation is fine. `Buffer.write!`, `Socket.send!`, etc. mutate external state without introducing ordinary source-level mutable values.
- Explicit consuming operations handle cleanup: `close!`, `destroy!`, etc. No RAII/destructors/finalizers.
- The root as built:

  ```ruby
  main! : Host => []
  exit! : (Host, U8) => []
  ```

  `Host` is authority, not a resource: it is passed freely and never consumed, and
  effects happen in the order they are written rather than by threading it. A status is a
  `U8`, since a byte is all of one every target keeps. Consuming `Host` at `exit!` was the
  earlier idea; linearity is kept for what a target says is consumed, such as a `File`.

- Native libraries should be wrapped behind Faun-native host APIs rather than exposing arbitrary C declarations directly.
- Trusted target/native-extension implementations may call dylibs and deal with pointers, ABI layouts, callbacks, etc., but the API exposed to user code should only contain ordinary values, opaque types, resources, borrow/consume contracts, and explicit effects.
- This lets Metal, Vulkan, Win32, proprietary dylibs, etc. be supported without importing C's pointer/aliasing/lifetime model into user code.

## A target's package

A target is one Faun package, `crates/frontend/std/targets/<target>`, with a
header like any other. Its root, `host.fn`, exports what a program sees as
`std.host`. Its `system.fn` is the bottom: what the system provides, as
definitions without a body, and what its flags and error numbers mean. Between
them are ordinary modules, such as `streams.fn` and `network.fn`.

Two things about it are special, and no more:

- **Only a target's package can leave a definition without a body.** The target
  answers one by its name. By convention they are all in `system.fn`, which a test
  checks.
- **A program is the host's `start!` of its `main!`.** The compiler runs
  `start!(main!)`, and the host says in Faun what a `main!` is passed:

  ```ruby ignore
  start! : (Host => []) => []
  start!(main!) -> main!(Host)
  ```

  So the compiler has no rule about `Host`. It is a type whose constructor the
  package keeps, and `start!` is not exported, since whoever called it would have
  one. A `main!` without a signature takes the one that `start!` gives.

The compiler also knows `dbg`, which writes though it is pure, and the printing
methods, whose results a program may ignore without a warning.

**A target keeps only what makes, holds or closes a `Handle`.** Everything else is
in a library, of two kinds:

- What a program builds on `std.host` is an ordinary package. The
  [poller](../crates/frontend/examples/libraries/poller/README.md) is one: it owns
  the sockets it waits on and decides what to do next, and asks the host only for a
  `Watcher`, which says which sockets are ready. Any program could write another.
- What the targets' own packages build on is in `targets/shared`, which each names
  in its header: the types, the argument text, and the loops that read or write a
  whole stream.

The shared package cannot import a target's `system`, so the thin modules over it,
such as `streams.fn`, are copied to each target that has them, and a test checks
that the copies agree.

Inside the package:

- **There is one linear type for each way the system has of closing something.**
  That is `Handle` on every system with files, and none on the NES or the
  Arduino. A `File` holds a `Handle`, so it is linear without the compiler
  knowing of files. An error about one names the `File`, the host's type that a
  program knows.
- **What works on something open is a method of `Handle`,** and the rest are
  functions. The standard streams are never closed, so they are `Stream`s, which
  read and write by the same two routines.
- **What could be misused is not exported from `system.fn`.** A call that takes an
  address, or reads past a short list, is called only there, by a function that
  cannot pass it a wrong one, as `accept!` calls `accept_from!`.
- **Only an answer that opened something makes a handle.** `opened` in `system.fn`
  reads one, and nothing makes a handle from any other number. A socket has an `id`,
  which a watcher reports it by, and which is only a number.
- **There is no single `syscall!`.** It could not be safe, and each system's
  numbers would be in every module above it.
- **The entry takes nothing.** The arguments are read by `argument_count` and
  `argument`, which answers one byte of one of them, or on Windows by
  `command_unit`, which answers one unit of the command line.

How many routines each target provides. The four closes and the two handovers to
a poller are now one `close!`, and sockets are written as files are. The
arguments, which were no routine before, take two:

| Target           | Before | After |
| ---------------- | ------ | ----- |
| `x86_64-linux`   | 26     | 22    |
| `aarch64-macos`  | 25     | 21    |
| `x86_64-windows` | 11     | 11    |
| `wasm32-wasi`    | 9      | 11    |
| `mos6502-sim65`  | 6      | 8     |
| `mos6502-nes`    | 4      | 4     |
| `armv6m-mkr1010` | 8      | 8     |

Concrete host modules and their APIs are brainstormed in [effects/](effects/README.md).
