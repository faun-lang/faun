# Host effects

This note owns how a target supplies what a program can do: the `Host` it
passes `main!`, what hosts share, and what belongs where in a target's
package. The packages in `std/targets/` own the mechanics.
What an effect is, and why authority is a value and a resource is linear,
is owned by [effects](forms/effects.md). Why each host contract has its
shape, and the contracts still to come, are owned by the
[host API design](effects/README.md).

## The host is the target's

- **`Host` is an ordinary record type, exported open.** Its fields are the
  capabilities the program is handed, and its `!` methods are actions on
  the whole program, such as `args!` and `exit!`.
- **What a program is handed is a field, and what it does is a `!`
  method.** `host.stdout` is a field, and `host.stdout.write!(bytes)`,
  `host.args!()` and `host.exit!(0)` are methods. A capability reached from
  another, such as a board's pin, is a field too: `host.pins.d0.output!()`.
- **Whatever comes from outside the program comes through an effect.** A
  value is pure only if it is computed from the program alone. The command
  line, the clock, the environment and random bytes come from the system,
  so each is read with a `!` call, and every routine a target declares is
  an effect. `host.args!()` reads the arguments each time it is called; a
  program that wants them once binds them once.
- **No capability type is exported with its constructors.** Each, such as
  `Stdout` or `Files`, keeps its constructor in the target's package, so a
  program cannot create one, and a `Host` a program builds contains only
  capabilities it already held. A host exports open only `Host`, records of
  capabilities such as the board's `Pins`, and plain data such as `Mode`. A
  test checks each target's export list. The language has no notion of a
  capability beyond that.
- **A host is divided into narrower values.** A program passes a library
  only the part it needs.
- **A target defines its host's API.** A program uses the methods it needs
  and never names or dispatches on a target. A target that cannot provide
  an operation with the required semantics omits it, and a program that
  calls it there is rejected at compile time.
- **What hosts share has one type on every host that has it.** The shared
  surface is in tiers, and `crates/cli/tests/host-surface/` writes every
  field's and method's type for each tier. Each target is checked against the tiers it
  implements.
- **A resource is an opaque type that the host defines** for external state
  with identity: a file, a socket, a GPU buffer. An effect on one may
  change that state. No source-level value changes.
- **Cleanup is an explicit call that consumes the resource.** There are no
  destructors and no finalizers.

## A target's package

A target is one Faun package under `std/targets/`, with a
header like any other. [Adding a target](../compiler/adding-a-target.md) gives
the smallest package that runs a program. These rules say what belongs
where:

- **Only a target's package may leave a definition without a body.** The
  target implements it by its name. They are all in its `system.fn`, which
  holds nothing else, as a test checks.
- **What could be misused is not exported from the package.** A routine
  that takes an address, or reads past a short list, is called only by the
  package's own modules, by a function that cannot pass it a wrong one.
- **Only a result that opened something becomes a handle.** Nothing builds
  a handle from any other number.
- **A target keeps only what creates, contains or closes a handle.**
  Everything else is a library. The
  [poller](../../examples/libraries/poller/README.md) is an
  ordinary package: it owns the sockets it waits on, and requests from the
  host only a watcher, which says which sockets are ready.
- **What targets share is one package** that every target's package uses.

## Rationale

### Why does the compiler have no rule about `Host`?

A program is the host's `start!` of its `main!`, and `start!` says in Faun
what a `main!` is passed: it builds the `Host` once, from capabilities only
the target's package can create. A private constructor makes each
capability unforgeable. So authority needs no feature of its own, and a
target can pass its `main!` something different without a change to the
compiler.

The compiler does know `dbg`, which writes although it is pure, and whose
result a program may leave on a line of its own without a warning.

### Why is reading the command line an effect?

A pure function's result follows from the program alone, so the compiler
may run it early, run it once for every call, or drop it when its result is
unused. None of that holds for what the system hands over, which can
differ from one run to the next. The arguments were a field `start!` filled
before `main!` ran, so every program paid to build the list, read or not,
and the system routines that read them had to pass for pure. As an effect,
`args!` costs a program only where it is called, and the rule has no
exception: every system routine is an effect.

### Why is `Host` not a resource?

`Host` is authority. It is passed freely and never consumed, and effects
happen in the order they are written, with no value threaded through them.
Linearity is kept for what a target says is consumed, such as a file.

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

A routine declared as consuming its first argument makes that argument's
type a resource. That is the one fact a target writes. A file contains a
handle, so a file is linear without the compiler knowing of files, and an
error about one names the file's type, the type a program knows. The NES
and the Arduino close nothing, and have no linear type.

Lending is the default and consuming is the exception. Whether a
parameter is lent or consumed is otherwise inferred
([effects](forms/effects.md#why-are-loans-inferred-with-no-borrow-syntax)).

### Why no single `syscall!`?

It could not be safe: any module could pass any number and any address. And
each system's numbers would be in every module above the one that declares
the routines.

### Why are the thin modules copied to each target?

The shared package cannot import a target's routines. So a thin module over
them, such as the one for streams, is copied to each target that has it,
and a test checks that the copies agree. The cost is the copies.

### Why not expose C declarations for native libraries?

A native library is wrapped behind a host API written in Faun's terms:
ordinary values, opaque types, resources and explicit effects. The trusted
implementation in the target may call a dynamic library and use pointers,
ABI layouts and callbacks. So Metal, Vulkan or Win32 can be supported
without bringing C's pointers, aliasing and lifetimes into a program. The
cost is that every library needs a wrapper before a program can use it.

## History

- **2026-12-17:** `Host` became a record exported open, whose capabilities
  and arguments are fields. Before, it was a sealed token and each was a
  method, `host.stdout()`.
- **2026-12-17:** Reading the command line became an effect, `host.args!()`,
  and the `args` and `argument_count` fields went: a field holds only a
  capability, and whatever comes from the system comes through an effect.
  A program counts its arguments with `host.args!()` and `len()`.
- **2026-12-19:** `print!`, `println!` and `print_lines!` came to return
  `{}`, ending the program with status 1 when their output cannot be
  written, and the compiler stopped knowing them. Before, they returned a
  `Result` that a program could drop without a warning.

## Related

- [Effects](forms/effects.md): `!`, capabilities and linear resources
- [Adding a target](../compiler/adding-a-target.md): the smallest package, and
  how a routine's signature is read
- [Host API design](effects/README.md): why each contract has its shape,
  and the contracts to come
