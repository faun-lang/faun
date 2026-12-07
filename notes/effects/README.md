# Host API design

This note owns why the host API has its shape: its goals, the method for
choosing a contract, and for each area what is decided, what is ruled out
and what is open. Most areas are not built, and each section says what is.
The host modules in `crates/frontend/std/targets/` own what is built and
its API. [Host effects](../host-effects.md) owns how a target supplies its
host.

## Notes

These areas have a note each:

- [console.md](console.md): args, environment, standard streams, exit,
  terminals
- [files.md](files.md): rooted directories and files
- [network.md](network.md): name resolution, TCP, UDP
- [events.md](events.md): the poller, and why its events are completions
- [processes.md](processes.md): spawning, pipes, waiting
- [audio.md](audio.md): audio output and input
- [graphics.md](graphics.md): windows, input, pixels, GPUs and
  target-specific graphics
- [bindings.md](bindings.md): calling C libraries without exposing C
- [roadmap.md](roadmap.md): what is built, and which effects to add next

## What the host API is for

A host API decides four things for a program:

1. **What may it touch?** Authority is a value the program was passed, never
   a global it can name.
2. **What does the call mean?** The program can rely on the same semantics
   on every target that claims the contract.
3. **What does it cost?** Ideally one platform primitive per call, with no
   runtime layer between them.
4. **Where can it run?** The contracts a program requires are checked at
   compile time against what a target provides.

The goals below follow from holding all four at once.

## Goals

- **No ambient authority.** `Host` is the root. Its components are derived
  from it by pure selectors and can be passed to a library on their own.
  Importing a module grants nothing.
- **Portability means checked requirements, not the lowest common
  denominator.** A target implements only the contracts it can honor exactly
  and omits the rest. A program that only writes standard output runs on
  sim65. A program that drives pins runs only on boards. Neither is a
  failure.
- **Weak primitives in the host, strong guarantees in Faun.** The host
  exposes the weakest guarantee that every good platform primitive already
  gives, such as a partial write. Stronger guarantees, such as writing
  everything or replacing a file atomically, are Faun library code over
  those primitives. This keeps the trusted surface small and the cost of a
  call at one primitive.
- **Bytes cross where they lie.** A write passes the list's own storage to
  the target, and a read fills storage the target is passed. Nothing is
  copied at the boundary, and the host allocates nothing.
- **Every host call returns.** A call may block, but no call takes over the
  program's control flow. A program that runs for a long time is a loop of
  its own over a [poller](events.md).
- **Resources are linear, and no cleanup is implicit.** Files, sockets,
  children, windows and audio streams are closed by an explicit `!` call on
  every path. The compiler never chooses between close and flush, or between
  wait and kill.
- **Errors are small closed tag rows per operation.** Structural tags let
  each operation return only the failures it can meet, with no umbrella
  error type. A caller's `?` joins the rows it meets. `Other(Nat)` keeps the
  platform code for logging, never for portable logic.
- **Programs can be tested without a real host.** Capabilities are used
  structurally, so a test can pass a helper a scripted fake that has the
  same methods.

## How to pick a portable semantics

For each proposed operation:

1. **List the cheapest primitive on each target family.** At minimum these
   are Linux syscalls, WASI preview 1 and 0.3, macOS, Windows through its
   system libraries, the browser through JavaScript imports, and a small
   board or sim65.
2. **Take the intersection of their guarantees.** That is the contract. A
   guarantee that one family cannot give without an emulation layer does not
   go in the contract.
3. **Require O(1) primitives per portable call.** If a target needs a loop,
   a helper thread or a shadow data structure to meet the contract, then
   either the contract is wrong, or that target should omit it and offer its
   own.
4. **Put the loop in Faun, not in the host.** Writing all of a list and
   reading a stream to its end work this way. That code is checked and
   portable, and it is written once for every target.
5. **Split a capability wherever a launcher would reasonably grant only part
   of it.** Examples: reading files versus writing them, and connecting
   versus listening.
6. **Name the non-portable part.** Case sensitivity, timestamp precision,
   directory order and durability are host properties. Document them, and
   do not pretend they are uniform.

A useful check: the contract should read as though it were written for the
most restrictive serious target (WASI or a board), while the Linux mapping
stays one syscall.

A structured result needs no new routine shape. The target fills a buffer
the program passed, as a read does, and the target's package parses its own
layout in Faun.

## Target families

The lowest stable interface to the operating system decides how a contract
is implemented:

- **Linux:** syscalls, in a static ELF with no libc. The syscall ABI is
  stable, so a Faun binary needs nothing else. It can speak Wayland over a
  raw socket, or drive `/dev/snd` and DRM with ioctls. It cannot use Vulkan
  or ALSA's library, which need `dlopen` and so a dynamic variant.
- **macOS:** the built target makes raw syscalls, with `libSystem` loaded
  and never called. Apple does not promise the syscall interface and has
  changed it: `gettimeofday`'s return convention changed in 10.12 and broke
  Go binaries, and Go has called `libSystem` since 1.11. Every macOS process
  loads `libSystem` from the shared cache anyway, so calling it would cost
  one indirect call per operation and keep the binary a single file.
- **Windows:** the functions of Windows's libraries, since Windows does not
  fix its system call numbers. Names are UTF-16, and I/O is
  completion-based.
- **WASI:** imports (`wasi_snapshot_preview1` today), with preopens as
  roots.
- **Browser:** JavaScript imports. Nothing may block the main thread, so
  only an event loop the host drives fits.
- **sim65 and boards:** ROM routines, MMIO and simulator hooks. Memory is
  tiny, and most contracts are absent.

## Resources

[Host effects](../host-effects.md#a-targets-package) owns the types as
built: one linear `Handle` per way the system closes something, wrapped by
each resource. The reasons for that representation:

- **The payload is visible to the host's modules and opaque everywhere
  else.** The constructor is not exported, so only the host's modules can
  build a resource or destructure one. They are trusted Faun code, and they
  need the handle to share routines: a connection and a file both write
  through one method of `Handle`. A fully opaque type that the target
  represents would turn every method into its own routine and add a compiler
  concept that private constructors already cover. Portability is
  unaffected, since portable contracts are method signatures and constraint
  aliases, which never mention the payload.
- **The backing type is fixed-width, not `Nat`.** It is `U32` for Linux and
  WASI descriptors and `U16` on sim65, whose word is 16 bits. `Nat` is
  unbounded, so a descriptor's width would depend on range analysis.
- **Routines take a `Handle`.** Even inside the host's modules a byte count
  cannot be passed as a descriptor. What is never closed, such as a standard
  stream, is a type of its own.
- **Compound backing is a record.** A resource backed by several ids and a
  descriptor is a record of them. Containing a `Handle` makes the whole
  record linear.
- **Resources derive no `equals`, `to_str` or `hash_into`.** Descriptor
  numbers never reach output, and resources cannot be compared.

## Clocks and entropy

Both clocks and entropy are built on Linux, macOS, Windows and WASI. sim65,
the NES and the board omit all three.

### Why are the wall clock and the monotonic clock separate capabilities?

The capability says which clock a program reads. The wall clock may be set,
so it may move backwards, and a program that measures with it is wrong
whenever someone sets it. The monotonic clock never decreases within one
run and is comparable only within it.

### Why `Instant`, `Timestamp` and `Duration`?

The names follow Rust and Jiff together. `Instant` is the monotonic moment,
as in Rust's standard library. Wall time is a `Timestamp`, as in Jiff, which
chose that name so that it is not mistaken for Rust's `Instant`. Temporal's
`Instant` means wall time, so that name stays off wall time.

`Timestamp` and `Duration` are in the standard library, since a program
creates one without a host. Both are exact: a `Timestamp` is an `Int` of
nanoseconds after the Unix epoch, and a calendar's day, month or time zone
belongs to a calendar library, as Jiff keeps `Span` apart from
`SignedDuration`. The wall clock cannot read a moment before 1970, since
the target returns a `U64`.

### Why is `Duration` signed?

An earlier moment less a later one is negative. Saturating that to zero, as
Rust's `Duration` does, hides the mistake. A `Duration` is an `Int` of
nanoseconds, so no sum overflows.

### Why does `Instant` show no number?

An `Instant` can be compared, subtracted and moved by a `Duration`, and has
no text and no number to read. Its representation can then change with no
program noticing: a `U64` as WASI stores one, signed as Go and Java store
one, or seconds and nanoseconds as Rust does.

Moving an `Instant` saturates at the latest moment a `U64` stores and at
the clock's start. As deadlines those mean forever and already past, which
is what was requested, so no sleep needs a `?`.

### Why does sleep take a deadline?

Sleeping until an `Instant` is the primitive, as C++'s `sleep_until`,
Swift's `sleep(until:)` and Tokio's `sleep_until` are. A loop that sleeps
by lengths drifts by its own work and by each oversleep. A loop that adds a
period to its deadline does not. Sleeping for a `Duration` is sleeping
until now plus that long.

A sleep never wakes before its deadline. How late it wakes is the target's:
timer slack, scheduling and a runner's rounding. A signal that wakes it
early is followed by another sleep to the same deadline, in Faun, which adds
no time. Sleep cannot fail, so it returns `{}`.

### Why does x86-64 Linux read the clock through the vDSO?

A read through the vDSO takes 16 ns, against 15.1 ns for C through glibc. A
read by syscall takes 205 ns. A program that reads no clock carries neither
the lookup nor its global word, and where the kernel mapped no vDSO a read
falls back to the syscall.

### Why does `Entropy` only return bytes?

A number, a float or a range is library code over bytes. A partial draw is no
use to a program, so the loop that draws until it has the count requested
is in Faun, and the method returns all of them or `EntropyUnavailable`. Faun
has no panics, so that failure is a value. It is rare: a sandbox that
rejects the call, or a WASI runner with no generator.

### Why is there no generator for secrets?

`Entropy` has two uses. A secret (a key, a nonce, a session token, an
unguessable id) is drawn from it directly, every time. Anything that wants
many draws or a repeatable run (simulations, shuffles, games, tests) seeds a
generator once from it, and every draw after that is pure.

A generator kept in the program for secrets would store its state as an
ordinary immutable value. One copy kept or used twice draws the same key
twice, and a process that forks or a machine restored from a snapshot
repeats it too. The operating system's generator has no state a program can
copy, and a syscall per secret is cheap at the rate anyone creates secrets.

### Why `Entropy`, and not `Random`?

The names follow the layers other ecosystems settled on. `Entropy` is the
source, named for what it grants. A generator is named for its algorithm,
`Pcg32`, never `Random`. `random` is the library that turns any generator
into the draws a program wants
(`crates/frontend/examples/libraries/random`).

## WASI

The `wasm32-wasi` target imports `wasi_snapshot_preview1`. Preview 1 is a C
ABI, which fits a first-order language and runs on every runtime. The WASI
target adapts Faun's portable contracts to WASI and is not a second design.
Where a WASI interface cannot meet a Faun contract, the target omits that
contract: WASI has no process spawning, for example.

WASI's capability model comes from Capsicum through CloudABI: a process
acts only through descriptors it already has, and a path is resolved
relative to a directory descriptor and may not escape it. Faun takes from
that line:

- **Capabilities as values, rooted directories as the filesystem.** The
  Linux target does the same with `openat2`.
- **Owned and borrowed handles.** WIT's `own<T>` and `borrow<T>` are Faun's
  consume and borrow, written at the interface where Faun infers them.
- **Worlds as named requirement sets.** A world is a constraint alias over
  the host, and requirement inference already computes the one a program
  needs.
- **Error enums per interface,** which match tag rows per operation.
- **Interfaces split by what a launcher grants.** A component that never
  imports sockets cannot use the network. Faun gets the same property from
  structural requirements.

Faun leaves:

- **Rights bitmasks.** Preview 1 gave every descriptor two 64-bit rights
  masks. They were hard to use, runtimes largely ignored them, and 0.2 did
  not carry them forward. Faun splits authority by type, not by bits on a
  handle.
- **Descriptor numbers and seek state.** Faun's resources are opaque.
- **Async as the base layer.** WASI 0.3 is async-first because its hosts
  must multiplex and component composition needs a shared scheduler. Faun
  keeps a blocking core, which serves batch programs and small targets, and
  a [poller](#events) for multiplexing.
- **Traps for host failures.** A contract violation is a compile error, and
  a host failure is a value.

A component target that imports 0.3 interfaces is not built. Lists, closed
tag rows, resources and UTF-8 strings each have a WIT counterpart. When a
call crosses into a component, the inferred borrow or consume must agree
with the WIT signature, and the target's package is where that would be
checked.

## Open questions

- How does a host module declare that one contract is split from another,
  such as reading a directory from writing it, without duplicating every
  method?
- Should portable contracts be versioned packages, or constraint aliases
  that the target modules satisfy?
- Does the report of what a program requires become a manifest a launcher
  enforces, as WASI worlds are?
- A benchmark needs an opaque value to time work that an optimizer may not
  move past a clock read.
- The host-surface test checks only types. A conformance test per contract
  would run one Faun program on every target that claims the contract and
  compare the outputs.
- **WASI.** When to add a component target that imports 0.3 interfaces.
