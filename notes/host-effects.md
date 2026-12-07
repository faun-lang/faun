# Host effects

This note owns how a target supplies what a program can do: the `Host` it
passes `main!`, what hosts share, and how a target's package is laid out.
What an effect is, and why authority is a value and a resource is linear,
is owned by [effects](forms/effects.md). The host modules still to come are
sketched in [effects/](effects/README.md).

## The host is the target's

- **`Host` is an ordinary type.** The target's package keeps its
  constructor, so a program cannot build one. The language has no notion of
  a capability beyond that.
- **A host is divided into narrower values,** such as `host.files` and
  `host.stdout`. A program passes a library only the part it needs.
- **What a program starts with is pure.** `host.args` is read as a field
  is, though `Host` contains nothing: the host requests it from the system.
- **A target defines its host's API.** A program uses the methods it needs
  and never names or dispatches on a target. A target that cannot provide
  an operation with the required semantics omits it, and a program that
  calls it there is rejected at compile time.
- **What hosts share has one type on every host that has it.** The shared
  surface is in tiers: the streams and files of every host, the generator
  and the monotonic clock of a host with an operating system, and sockets
  with a watcher. `crates/cli/tests/host-surface/` writes every method's
  type for each tier, and each target is checked against the tiers it
  implements.
- **A resource is an opaque type that the host defines** for external state
  with identity: a file, a socket, a GPU buffer. An effect on one may
  change that state. No source-level value changes.
- **Cleanup is an explicit call that consumes the resource,** such as
  `close!`. There are no destructors and no finalizers.

## A target's package

A target is one Faun package, `crates/frontend/std/targets/<target>`, with
a header like any other. Its root, `host.fn`, exports what a program sees
as `std.host`. Its `system.fn` declares what the system provides, as
definitions without a body, and says what the system's flags and error
numbers mean. Ordinary modules, such as `streams.fn` and `network.fn`, are
between them. [Adding a target](machine/adding-a-target.md) gives the
smallest package that runs a program.

Two things about the package are special:

- **Only a target's package may leave a definition without a body.** The
  target implements it by its name. By convention they are all in
  `system.fn`, which a test checks.
- **A program is the host's `start!` of its `main!`.** The compiler runs
  `start!(main!)`, and the host says in Faun what a `main!` is passed:

  ```ruby ignore
  start! : (Host => []) => []
  start!(main!) -> main!(Host)
  ```

  `start!` is not exported, since whoever called it would have a `Host`. A
  `main!` without a signature takes the one that `start!` gives.

The compiler also knows `dbg`, which writes although it is pure, and the
printing methods, whose results a program may ignore without a warning.

Inside the package:

- **A target keeps only what creates, contains or closes a `Handle`.**
  Everything else is a library. The
  [poller](../crates/frontend/examples/libraries/poller/README.md) is an
  ordinary package: it owns the sockets it waits on, and requests from the
  host only a `Watcher`, which says which sockets are ready.
- **What targets share is in `targets/shared`:** the types, the argument
  text, and the functions that read or write a whole stream.
- **What operates on something open is a method of `Handle`.** The standard
  streams are never closed, so they are `Stream`s.
- **What could be misused is not exported from `system.fn`.** A routine
  that takes an address, or reads past a short list, is called only there,
  by a function that cannot pass it a wrong one.
- **Only a result that opened something becomes a handle.** Nothing builds
  a handle from any other number. A socket's `id`, by which a watcher
  reports it, is only a number.
- **The entry takes nothing.** A program reads its arguments through
  routines, one byte at a time.

## Rationale

### Why does the compiler have no rule about `Host`?

`start!` says in Faun what a `main!` is passed, and a private constructor
makes `Host` unforgeable. So authority needs no feature of its own, and a
target can pass its `main!` something different without a change to the
compiler.

### Why is `Host` not a resource?

`Host` is authority. It is passed freely and never consumed, and effects
happen in the order they are written, with no value threaded through them.
An earlier idea consumed `Host` at `exit!`. Linearity is kept for what a
target says is consumed, such as a `File`.

### Why is an extra a type of its own?

Something only one host has, such as a file watcher, is a type that only
that host can build. It is not a method or an option added to a shared
type. So nothing shared changes when one host gains something, and a
program that uses the extra on another host is rejected with the name of
exactly what is missing.

### Why check the shared surface with a test?

A host that drifts from the others then fails a test in the compiler's
repository. Without the test, the first sign would be a program that ran on
one host and is rejected on another.

### Why one linear type for each way the system closes something?

A routine declared as consuming its first argument, `close!`, makes that
argument's type a resource. That is the one fact a target writes. A `File`
contains a `Handle`, so a `File` is linear without the compiler knowing of
files, and an error about one names the `File`, the type a program knows.
The NES and the Arduino close nothing, and have no linear type.

Lending is the default and consuming is the exception. Whether a
parameter is lent or consumed is otherwise inferred
([effects](forms/effects.md#why-are-loans-inferred-with-no-borrow-syntax)).
An optional `consume` in a signature, checked against the inferred
contract, is the way to make it visible.

### Why no single `syscall!`?

It could not be safe: any module could pass any number and any address. And
each system's numbers would be in every module above `system.fn`.

### Why are the thin modules copied to each target?

The shared package cannot import a target's `system`. So a thin module over
it, such as `streams.fn`, is copied to each target that has it, and a test
checks that the copies agree. The cost is the copies.

### Why not expose C declarations for native libraries?

A native library is wrapped behind a host API written in Faun's terms:
ordinary values, opaque types, resources and explicit effects. The trusted
implementation in the target may call a dynamic library and use pointers,
ABI layouts and callbacks. So Metal, Vulkan or Win32 can be supported
without bringing C's pointers, aliasing and lifetimes into a program. The
cost is that every library needs a wrapper before a program can use it.

## Related

- [Effects](forms/effects.md): `!`, capabilities and linear resources
- [Adding a target](machine/adding-a-target.md): the smallest package, and
  how a routine's signature is read
- [The effects brainstorm](effects/README.md) and its
  [roadmap](effects/README.md#order-of-work): host modules to come
