# Host API design

This note owns why the host API has its shape: its goals, the method for
choosing a contract, and for each area what is decided, what is ruled out
and what is open. Most areas are not built, and each section says what is.
The host modules in `std/targets/` own what is built and
its API. [Host effects](../host-effects.md) owns how a target supplies its
host.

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

- **No ambient authority.** `Host` is the root. Its capabilities are its
  fields, such as `host.stdout`, and each can be passed to a library on its
  own. What a program is handed is a field, and what it does is a `!`
  method.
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
  its own over a [poller](#events).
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
- **Resources derive no `equals`, `inspect` or `hash_into`.** Descriptor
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
(`examples/libraries/random`).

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

## Startup values and standard streams

The arguments, `exit!`, the three standard streams, printing, the runners
and a reader of lines are built on every target with an operating system
and on sim65. The environment, buffering, terminals and the exit split are
not built.

- **What the system hands a program at startup is read with an effect,**
  such as `host.args!()`, which builds the list of arguments each time it is
  called. A program that never reads them pays nothing for them: a hello
  world compiles to the same bytes on x86-64 Linux and sim65 as it did when
  `args` was a field.
- **The standard streams are unrestricted services, not resources.** They
  are granted independently: a library that logs can take `Stderr` alone.
- **A read returns `End` at the end of input.** An empty list could not be
  told apart from a read of zero bytes.
- **Each operation has its own error row.** A stream's read or write cannot
  meet `NotFound` or `NotEmpty`. Tag rows join where `?` meets them, so
  callers lose nothing. `IoError` is their union for a program's own
  signatures.
- **Closing returns a `Result`.** A number that is always zero says
  nothing.
- **The Windows target sets the console's output code page to UTF-8** while
  the program runs and restores it after, so standard output stays a byte
  stream.

### Why are the arguments bytes?

`host.args!()` answers the program name followed by its arguments as
`List(List(U8))`. Unix and sim65 supply bytes. The WASI target copies the
bytes its preview 1 runtime supplies. Windows splits its command line
using the Microsoft C runtime's rules and encodes it as UTF-8, replacing
unpaired UTF-16 surrogates with U+FFFD.

`run!` and `run_stdin!` pass those byte lists to the application. Programs
that need text call `Str.from_utf8` and handle its error. Decimal digits and
the signs are ASCII, so `Nat.from_utf8` and `Int.from_utf8` read a
number straight from the bytes.

History. The arguments used to be validated as text on first read, and the
program exited with status 1 if any was malformed. Until 2026-12-17 they
were read by a method, `host.args()`, on each call; then, briefly, they
were a field, `host.args`, which `start!` built before `main!` ran; since
2026-12-17 they are read by the effect `host.args!()`.

### Why does `exit!` take a `U8`?

Linux keeps only the low 8 bits of a status, so a `Nat` status of 256
reported success. `U8` states the portable range in the type. The cost is a
real modulo where a status is computed from a `Nat` and the machine tier
cannot see the guard that bounds it.

### Why are broken pipes values?

Writing to a pipe nobody reads raises `SIGPIPE` on Linux, which ends the
process by default. The Linux target ignores the signal before anything
else runs in a program that writes, so the write returns `Err(BrokenPipe)`,
as it does under WASI and Windows. That costs 25 bytes of code in every
program that writes.

- **C** keeps the default. `| head` ends a program quietly, but control
  leaves from inside a write, with no `Result` and no cleanup. That is the
  surprise control flow Faun rules out, and it would make Linux the one
  target where a write can end the program.
- **Go** splits by descriptor: a broken pipe on stdout or stderr ends the
  program, and on any other descriptor it is an error. That is consistent
  within Linux, but a write still ends the program.
- **Rust**, **Python** and **Node** ignore the signal, as Faun does. Their
  known cost is `rust-tool | head` printing "failed printing to stdout:
  Broken pipe", because each program must handle the error. Faun's runners
  handle it for the common case: a runner whose output meets `BrokenPipe`
  finishes quietly with status one.

Printing is the one exception, made on purpose: `print!`, `println!` and
`print_lines!` return nothing, and a print whose output cannot be written
ends the program with status 1 through `exit!`, on every target alike
([effects](../forms/effects.md#why-does-a-failed-print-end-the-program)).
So a printing loop stops when its reader is gone. A program that writes
with `write_all!` and drops its `Result` gets a warning.

### Why is a reader a value?

A reader holds a stream, the bytes read from it and not yet returned, and
whether it has ended. Each read returns the reader to read on from, so the
program passes it along as it passes any state. Nothing is buffered in the
host and nothing is global, and taking three lines asks for as many reads
as those lines need, usually one.

A line's end is searched for in the bytes not yet returned, and a chunk of
64 KiB is read onto them only where none is there. So each byte is searched
once, a line is a view of the chunk it lies in, and only a line a read cut
in two is copied, once, when the next chunk is read onto it. `lines!` is
built on it: on 100 MB of text it holds the chunks and the lines, and reads
nothing twice.

An older reader still holds what it held. Reading it again returns those
bytes again, and then what follows in the stream, which the system's
position has moved past. A reader of a file is a resource by containment,
so the compiler rejects that. Standard input is not a resource, so a
reader of it is not one either.

### Why does the host not buffer?

Each write is one `write` syscall, one `fd_write` or one `WriteFile`.
Buffering would be a Faun value threaded through the program, so its cost
and its flush are visible. A buffer over a standard stream is not linear. A
buffer around a file is linear by containment, and must be flushed and
closed explicitly. No buffer type is built.

### What is decided for what is not built?

- **The environment is a snapshot capability with a pure lookup and no
  `set!`.** The environment is ambient configuration, which capabilities
  exist to stop, and a snapshot taken once at startup never changes. A
  child's environment is given explicitly where the child is spawned. A
  WASI runtime passes only the names it was configured to pass. A native Linux
  binary has no launcher, so its target passes the real environment.
- **A terminal is a separate, optional contract.** A pipe has no size, and
  a board has no terminal. Colors and cursor movement are bytes on standard
  output and belong in a library.
- **Raw mode is a linear value.** It is a change to shared state that must
  be undone, so the checker requires the program to restore it on every
  path. A crashed program that leaves the terminal in raw mode is the bug
  class that destructors try to solve implicitly.

## Files

Built: opening a name with a mode, confined to the directory the program
starts in, and a linear file with partial reads and writes, reads onto a
list, writes of several pieces at once, its size, and a close. Linux, macOS,
WASI and Windows enforce the confinement in the system. sim65 checks names
textually, and has no size. On x86-64 Linux alone, a `Directories`
capability opens a directory beneath where the program runs, and a linear
`Directory` lists its entries, inspects one name in it, and opens one
directory in it, as [below](#why-does-a-directory-take-names-of-one-part).
Nothing else in this section is built.

- **A mode is a sum, not a record of flags.** Each mode maps to one fixed
  set of flags per target.
- **Linux opens every file with `O_CLOEXEC`.** Otherwise every open file
  leaks into every child once processes exist.
- **Reads and writes are partial.** Reading to the end and writing all of a
  list are Faun loops.

### Why does a read fill onto a list?

A read is `read`, `fd_read` or `ReadFile`: the system copies up to a count
of bytes into memory the caller owns, after what is there. The primitive
says the same: the list it is passed, followed by what was read, and how many
came. Where nothing else holds the list and it has room, the bytes land after
it in place; otherwise it grows first, as a push does. A fresh chunk is a
read onto `[]`. The reverse costs a copy of every byte: reading whole input
in fresh chunks joins each onto the growing list.

So reading to the end copies each byte out of the system once, and again
only where the room runs out and grows. A file's size makes the room once:
the first read asks for all of it and one byte more, which finds the end
without growing. On 100 MB from a file that is one allocation of the input's
size, an `fstat` and two reads, where chunks joined onto a growing list held
290 MiB and made 1,600 reads. The size is a hint, never the end. A file can
change while it is read, and one the system makes as it is read, such as
under `/proc`, says zero, so the read goes on until the system says the
end.

A failed read returns the list unchanged beside the error. A read loop that
meets an error keeps what it read.

### Why a write of several pieces?

`writev` on Linux and macOS and `fd_write` on WASI take several runs of bytes
in one call. A writer flushing what it holds, or a line and its end, then
needs no copy into one list first. The pairs of addresses and lengths are in
the caller's frame, for 64 pieces at most a call. More pieces is a partial
write, as a write that takes fewer bytes is, and the loop that writes them all
is Faun. Windows and sim65 write each piece in turn, in Faun, while each goes
whole.

### Why directory capabilities?

Directory capabilities would replace the single files service. That is the
Capsicum and WASI preopen model, and it gives a program as many roots as it
was granted. Authority is split by type, never by bits on a handle: a
read-only directory opens, lists and inspects, and a directory also
creates, writes, removes and renames. A root directory is unrestricted,
since its descriptor is the host's and lives for the whole program.

### Why are names checked before the host is called?

A name is a `Str` of `/`-separated components relative to a directory
capability. `..`, a leading `/`, an empty component and NUL are rejected in
Faun code that every target shares. Symlinks cannot escape either. A target
that cannot confine symlinks, such as sim65, treats them as unsupported. It
never weakens the rule.

Names that Windows cannot create are rejected on Windows only. Which names
are valid is a host property, and so are case sensitivity and Unicode
normalization. They are documented, not emulated. A portable lint could
warn about such names everywhere ([lints](../../compiler/lints.md)).

### Why does a directory take names of one part?

A walk over a tree opens each directory once and asks about each name in
it. Opened, a directory is a descriptor, and a name in it is one
`fstatat`, `getdents64` or `openat2` from that descriptor, which the
kernel does not resolve again from the start. A name of one part, which is
not `.` or `..` and holds no `/` or zero byte, with links not followed,
cannot leave the directory, so nothing more confines it. A name of more
parts is rejected in Faun as `Malformed`, and `..` as `Escapes`, before the
system is called. A walk then costs one call to open a directory, one to
rewind it, a read for every 32 KiB of entries, and one call for each name it
inspects.

`inspect!` never follows a link: a link is `Link`, and its size is the
length of the name it leads to, as `lstat` says. A link to a directory is
not opened as one, `NotADirectory`. So a walk never leaves the tree and
never visits a directory twice through a link.

A listing returns each entry's kind beside its name, since Linux returns it
in the same read. Some filesystems, such as ext2 made without file types,
return no kind. There the target asks `fstatat` for that entry alone, so a
program always sees a kind.

A name is bytes on Linux and text in Faun. A listing that meets a name that
is not UTF-8 returns `InvalidUtf8`: it never skips the entry or changes its
name, either of which would make a walk report a tree that is not there.
A listing reads from the start each time, so listing twice returns the
directory twice.

`Directories` is a capability of its own, not a method of `Files`, since
only Linux has built it, and an extra is a type of its own
([host effects](../host-effects.md#why-is-an-extra-a-type-of-its-own)). It
is the read-only directory of [directory capabilities](#why-directory-capabilities): it opens, lists and inspects,
and holds no file of its own yet.

### What is decided for the rest?

- **A file opened to read, to write, or for both would be three types.**
  That turns a write to a file opened for reading into a type error where
  it is `EBADF` today. All three are linear.
- **Positional reads and writes are primary for random access.** `pread`
  and `pwrite`, WASI's `fd_pread`, and `ReadFile` with an offset are each
  one call with no cursor state, and they are what a database or an archive
  reader wants. Streams keep the cursor, because the kernel keeps it
  anyway.
- **Offsets are `U64`.** File sizes are bounded by the host, not by `Nat`,
  and the type says so.
- **Syncing is its own operation.** Durability is never implied by closing.
- **Listing returns the whole directory as a list, in an unspecified
  order.** The platform's cursor is a detail Faun should not see, and very
  large directories are rare. Built on Linux.
- **Only a rename within one directory capability promises atomicity.** A
  rename across capabilities might cross filesystems.
- **A timestamp has host precision, and unknown is a valid result,** as on
  FAT and some WASI hosts.
- **Replacing a file atomically is library code:** write a temporary
  sibling, sync it, and rename it over the target. No host needs a
  primitive for it.

### What is left out?

- **A current working directory.** It is process-global mutable state. The
  starting directory is the root.
- **Absolute paths.** A tool that needs `/etc/hosts` is granted a read-only
  directory for `/etc` by its launcher, or uses a root that only
  full-authority targets offer.
- **`mmap`.** A mapped file changes under the program when another process
  writes it, which breaks value semantics for a list of bytes. A target may
  map a file privately to read all of it, as its own optimization.
- **Locks, permissions, ownership and extended attributes.** These are
  Unix-specific or Windows-specific contracts, if they are ever needed.

## Networking

TCP serving and a watcher are built on x86-64 Linux and Apple Silicon
macOS, and the poller and http libraries are built over them. Connecting,
name resolution, UDP and Unix sockets are not built.

Decided while building TCP serving:

- **`SO_REUSEADDR` is always set.** A server restarted at once can bind its
  address while connections from before wind down.
- **A connection reads and writes as a descriptor.** Receiving is the
  stream read that files use, and sending is the write. The `sockaddr` is
  bytes built in Faun and passed as a file name is.
- **Deadlines are on the poller's operations,** not on the blocking calls,
  which wait as long as it takes.
- **A send to a reset peer is `Err(BrokenPipe)` and never a signal,** since
  the Linux target ignores the signal in any program that writes
  ([broken pipes](#why-are-broken-pipes-values)). Sending with
  `MSG_NOSIGNAL` would keep a socket write safe even in a program that
  never ignored it.

### Why are resolution, connecting, listening and UDP separate capabilities?

A launcher can reasonably grant any subset. A crawler needs to resolve and
connect. A server needs to listen, and maybe nothing else. Each socket kind
is its own linear resource. A narrower grant, such as connecting only to
certain hosts or listening on one port, is carried as a value and not as a
type: the type states the category of authority, and the value stores its
scope, as with directory roots.

Addresses are plain values, and parsing one is pure library code. Only
resolution touches the host. It is its own capability because it is the
operation with the most policy per platform: `/etc/hosts`, `nsswitch`,
split DNS and search domains.

### Why would Linux resolve names in Faun?

Linux with no libc has no `getaddrinfo`. The target needs its own stub
resolver, which reads `/etc/resolv.conf` and `/etc/hosts` and sends UDP to
the nameserver. That is Faun code over the UDP contract, so UDP comes
first. It will not honor `nsswitch`, which is the usual cost of a static
binary. Go's pure resolver does the same.

### What is decided for the rest?

- **A connection has the same stream shape as a file.** A structural bound
  lets one function copy from any source to any sink.
- **Half-close is a type change.** After a shutdown the program can only
  read, so the call returns a value that can only read. Linearity gives
  this typestate for free.
- **No socket options at first, except `TCP_NODELAY`.** Latency-sensitive
  code needs it, and it means the same everywhere.
- **A datagram goes whole or not at all,** so sending one returns no count.
  Truncation on receipt is reported where the platform reports it.

### What is left out?

- **TLS and HTTP in the host.** These are libraries or separate host
  contracts. Where the platform has a trusted TLS stack, a contract can use
  it. On Linux with no libc, TLS is a Faun library, which is large but pure
  apart from entropy and the clock.
- **Unix domain sockets.** A separate Unix-only contract, rooted in a
  directory as files are. It matters for Wayland and for local daemons.
- **Raw sockets and ICMP.** Target-specific.
- **TCP and UDP in a browser.** A browser has only `fetch`, WebSocket and
  WebRTC, so a browser target would omit connecting, listening and UDP and
  offer HTTP and WebSocket contracts.

## Events

The [`poller`](../../../examples/libraries/poller/README.md)
is built, as an ordinary library. The host, on x86-64 Linux and Apple
Silicon macOS, has only a watcher, which is given sockets to watch and reports
which are ready, over `epoll` or `kqueue`. A program's loop is one function
that calls itself last, which replaces itself, so it runs for as long as
the program does. Faun has no async, no
threads and no effectful callbacks.

### Why are sources operations, and events completions?

A source is an operation the poller performs, and its event is the
operation's completion, carrying the resource and a value the program
chose. The alternative registers readiness, as `epoll` does, and the
program then reads.

- **Both kinds of OS primitive implement completions natively.** A
  readiness backend waits until the stream is ready and then makes the
  syscall. A completion backend (io_uring, IOCP) submits the operation and
  waits for it to finish. Readiness can emulate completion for the price of
  one syscall. Completion can emulate readiness only with tricks.
- **WASI 0.3 and the browser fit directly.** Each waiting operation becomes
  a pending future, a stream read or a promise.
- **Faun avoids the buffer-ownership problem of Rust's io_uring.** An
  operation in flight owns its buffer, and in Rust dropping the future
  while the kernel still writes into the buffer is the known cancellation
  hazard. In Faun the buffer and the resource are both in the poller, and a
  program cannot touch either until the event returns them.
- **The program's step gets simpler.** The data arrives in the event, so
  no step reads after a readiness report and handles a read that would
  wait.
- **Backpressure stays explicit.** A send returns how much went, and the
  program queues the rest again.

The cost is that one resource cannot have a read and a write outstanding at
the same time, since the poller stores each resource once.

### Why does the poller own what it waits on?

A source's resource moves into the poller when it is added and comes back
in an event, so a program cannot read a stream while a receive is
outstanding on it. Linearity is what makes exposing `epoll` safe. The value
carried with a source is a continuation written as data: what an async
compiler would hide in a generated state machine, Faun keeps as a named
value.

### Why is the poller a library over a watcher?

A target keeps only what creates, stores or closes a handle
([host effects](../host-effects.md#a-targets-package)). Which operations
wait, their deadlines and the choice of what to do next are values and a
pure step, so they are Faun code that any program could write differently.
The host's part is the readiness report alone.

### Why is each socket watched once, for both directions?

The watcher reports a change once, as it happens (`EPOLLET` on Linux,
`EV_CLEAR` on both of kqueue's filters on macOS). The poller performs an
operation at once where its socket was last reported ready. It waits only
after the operation would wait, or after a read or a write moved less than
was requested. A request to a server then costs one read and one write, and
no call to change what the kernel waits for.

### Why are operation deadlines not kept in order?

An operation's deadline is stored with the operation. Once the soonest
deadline passes, the poller looks at every operation once and returns those
past theirs. Adding and finishing an operation then costs nothing more,
and most operations finish before their deadline. Timers are rarer and
should fire on time, so they are kept in deadline order.

### Why is a timer one-shot?

Every source is waited on once. A periodic timer arms itself again in the
program's step, which keeps drift visible: it schedules relative to the
intended time, not to when the step ran.

### Why is `Signals` a capability of its own?

A program that waits on it learns once that Ctrl-C or whatever runs the
program requests it to stop, where otherwise the program is stopped at
once. Keeping a program from stopping is authority over it, so a library
needs `Signals` to do it. Like every source it is waited on once: after it
fires, a second Ctrl-C during shutdown stops the program at once.

### How does a program avoid writing a state machine by hand?

The cost of the poller is inverted control flow. "Connect, send, read the
reply, parse it" is a state machine written by hand, since there are no
async functions and no stored closures. Three layers keep most programs
away from that:

1. **Blocking calls for batch work.** Most tools never multiplex, and the
   blocking API is the default.
2. **Protocol libraries as pure step functions,** the style of Python's
   `h11` or Rust's `quinn-proto`. A protocol is a function from a
   connection's state and an event to a new state and actions, with no
   effects, so it is testable without a network.
3. **Runners.** A library supplies the event handling and takes the app's
   pure function, which second-class functions allow. A server author
   writes a function from a request to a response and never sees an event.

A program may still call a blocking operation between events. It stalls
every other source for as long as it takes, as Node's `fs.readFileSync`
does.

## Processes

Nothing is built. WASI, a browser and sim65 have no processes, so their
targets omit the contract.

- **A child is spawned from a complete, explicit description.** Nothing is
  inherited unless the description says so: no environment, no working
  directory, no open descriptors.
- **A child is a linear resource, and so is a pipe.** Reaping is an
  explicit wait, never a finalizer. Pipes are separate resources, so they
  can be closed independently.
- **No `fork`.** It cannot be implemented on Windows, WASI or the browser,
  and it duplicates Faun's heap and linear resources. Every platform has a
  spawn in the style of `posix_spawn`.
- **The program to run is a value derived from a capability, not a
  string.** A lookup on `PATH` depends on the ambient environment, so it is
  an explicit operation. Either way, the authority to run programs is
  visible.
- **A child inherits a stream only through the parent's capability for
  it,** so a library that cannot write to standard output cannot give a
  child permission to either.
- **The Windows target joins the arguments into one command line** by the
  Microsoft C runtime's rules, which is correct for nearly every program.
- **An exit by signal is in the result's row on every target,** so a
  program that matches exhaustively is portable. A Windows target never
  produces it.
- **Replacing the program returns only on failure,** so its success type
  is the empty `[]`. No linear resource may be live at the call, as at
  `exit!`. It is a Unix-only contract.

### Why does the host run a child and collect its output?

Reading a child's standard output and standard error with blocking reads,
one after the other, deadlocks as soon as the child fills the other pipe.
Only the host can wait on two descriptors at once without a poller. So one
call writes the child's input, drains both outputs and reaps the child.
Nothing linear escapes it, so it is the friendliest form for scripts.

### Why would a Linux child be a pidfd?

A pidfd is a descriptor like any other. Waiting and killing are descriptor
calls, and a watcher can wait on a child's exit as it waits on a socket.
There is no `SIGCHLD` handler and no global reaping.

The spawn is a `clone3` with vfork semantics and then `execve`, which avoids
copying the address space, and with no libc there is no `atfork` state. The
child side of the clone only rearranges descriptors, and the target has to
emit that code directly. It also restores the default for `SIGPIPE`, which
a Faun program that writes ignores and a child would inherit
([broken pipes](#why-are-broken-pipes-values)).

Processes give coarse parallelism with no new language semantics: each
child has its own heap and `Host`, and talks through pipes.
Finer forms are an [open question](../forms/effects.md#open-questions).

## Audio

Nothing is built. Audio is the hardest of these contracts for Faun. Most
platforms call a function on a real-time thread to request frames, and
Faun cannot pass a platform an effectful callback or let the host retain a
function after a call returns.

- **A batch program pushes frames to a stream,** as it writes bytes to
  standard output. The write is partial and blocks while the device's
  buffer is full.
- **An interactive program learns from the poller that frames are wanted,**
  renders them from its state and writes them without blocking. Every step
  must then finish within the host's buffer depth, which is the latency.
  That is the contract a game's audio thread already has, moved to the one
  thread.
- **A platform's callback never calls into Faun.** Trusted code below Faun
  copies from a ring buffer that the program fills, writes silence and
  counts an underrun where the ring runs dry, and wakes the poller below a
  threshold. The same form fits a board, where the interrupt for a half
  buffer is the event.
- **The format is negotiated, not demanded.** Opening requests a rate and a
  channel count, and the stream reports what the device runs. Resampling is
  a Faun library.
- **Samples are `F32`, interleaved.** Every modern mixer is float
  internally, and a portable contract should pick one type.
- **Time is counted in frames played.** That is the one clock that stays in
  sync with what is heard.
- **Underruns are counted, not returned as errors.** A glitch is a quality
  problem, not a reason to abort a `?` chain.
- **Opening an input can be denied,** since a platform prompts for the
  microphone.

### Why not a pure render callback?

A pure function from a state and a frame count to a state and samples
could run on the real-time thread with no effect-ordering problem. It fails
on three counts:

1. The host would have to retain the function value across returns, which
   second-class functions forbid, and the state would have to live in the
   audio thread.
2. Faun's runtime allocates and counts references, and neither is real-time
   safe unless the target proves the render path free of allocation.
3. Changing the state from the program (a note on, a volume change) needs a
   channel into the audio thread, which is shared-memory concurrency.

It remains a possible later contract, for a render function that the
compiler proves bounded and free of allocation.

## Graphics and input

Only the Nintendo Entertainment System's picture and controller are built,
in `std/targets/mos6502-nes/host.fn`. Graphics is where
portable and efficient pull hardest in opposite directions, so the design
is layered. Each layer is its own optional contract, and a program that
uses a lower layer runs in more places:

1. **Display:** windows, input events and frame timing.
2. **Surface:** present a pixel buffer the program computed.
3. **GPU:** a portable contract modeled on WebGPU.
4. **Native:** Metal, Vulkan, Direct3D 12, a console's picture chip. A
   program that uses one compiles only for that target.

### What is decided for windows and pixels?

- **The host signals when to draw.** Every window system has a callback
  that means "draw now, it will be shown at the next vblank". The program
  never busy-loops or sleeps for pacing, and a hidden window draws nothing.
- **Keys and text are separate events.** Physical keys are for games and
  shortcuts, and composed text is for typing. Conflating them is the
  classic cross-platform input bug.
- **A request to close is only a request.** The host never destroys a
  resource on the program's behalf.
- **Presenting pixels costs one copy per frame,** into memory the
  compositor can read. At 1920×1080 that is 8 MB, about a millisecond,
  which suits everything except a demanding game.
- **The pixel format is fixed at BGRA8,** which Wayland, Windows bitmaps
  and most framebuffers take natively.
- **A static Linux binary can open a Wayland window.** Wayland is a
  documented binary protocol over a Unix socket, and its shared memory is
  syscalls.
- **Rendering is pure.** A function from a state to pixels is testable
  without a display, and a software-rendered toolkit is library code.

### Why a GPU contract shaped like WebGPU?

- WebGPU was designed as the safe, validated intersection of Vulkan, Metal
  and Direct3D 12. That is this note's method, already carried out by a
  standards body.
- It has no pointers in its API. Buffers are handles and data moves as
  bytes, which matches Faun's rule that the host never stores an address
  into Faun memory.

A frame touches dozens of buffers, textures and pipelines. If each were a
linear resource, programs would be miserable to write. So the device is the
only linear resource, and objects created from it are unrestricted typed
indices that are valid until the device is destroyed. Using a destroyed
object is a validation error the device reports, as in WebGPU, not
undefined behavior.

A frame's commands are a Faun value built by pure code, and submitting them
is the only effect.

On Linux this layer needs Vulkan's loader, and so a dynamically linked
variant.

### What did the NES decide?

- **The loop is the program's, and it blocks.** Waiting for a frame returns
  once the frame has been shown, so a game is one effect that calls itself
  last. The vblank interrupt is handled below Faun, by a routine the
  cartridge carries, and never calls into the program.
- **Effects write memory, not the picture.** The picture chip may be
  written only in the two thousand cycles after a picture is drawn, and
  compiled Faun cannot count cycles. So effects write shadows in the
  console's memory, and the interrupt routine copies them in a fixed time
  once the program says the frame is ready. A program that takes longer
  than a frame shows the last frame it finished.
- **Effects take scalars.** A frame described as a list and passed whole
  would be the pure design. On this machine building the list costs more
  than the frame has: three sprites moved by `map` take 44 thousand cycles
  of a frame's 30 thousand. Bytes known before the program runs, the
  pictures and the colours, are passed as lists, since those lie in the
  cartridge and cost nothing to build.
- **The rules stay pure.** A game's step names nothing of the console, and
  `faun test` checks it on any machine.

### What is left out?

- **Drawing primitives in the host,** such as lines, text and rectangles.
  That is a library over pixels or the GPU layer. In the host, every target
  would implement a 2D renderer again.
- **Native widgets.** A portable widget contract is a toolkit design
  problem, and it cannot be O(1) per call.
- **Callbacks that re-enter.** Win32's window procedure and macOS's run
  loop call into the program while it is inside a host call. The target
  queues what arrives and delivers one event at a time.

## Bindings to C libraries

Nothing is built. Faun source never sees a C declaration, a pointer or a
calling convention ([host effects](../host-effects.md#why-not-expose-c-declarations-for-native-libraries)).
A binding is trusted code in a target, reviewed as a host module is.

### What is ruled out?

- **A general declaration format.** A C header only works because a C
  compiler stands behind it and supplies layout, aliasing and lifetimes. A
  format that says all of that would be a research language, and one that
  says less would be C's unsafety with new syntax.
- **Binding a library without recompiling the compiler.** No user needs
  it.
- **Pointers and buffers in the language.** A binding allocates, calls,
  copies out and frees. Nothing a program has is an address, so nothing
  leaks and nothing is used after it is freed.
- **Pinned struct layouts.** A binding copies a record's fields into a
  region laid out as C expects, so the record keeps the representation the
  compiler chose. The cost is a copy per call.
- **Inline assembly in a declaration.** A declaration says where a routine
  is. The target's code says what it does.
- **Static libraries.** A symbol resolved at link time is a second
  mechanism, and most static C libraries depend on libc.
- **More than one ABI per target.** A target with two calling conventions
  is two targets.
- **Effectful callbacks.** An effect's order is its dataflow, and a call C
  makes into the program has no dataflow edge from the program.

### What is the direction?

- **A small annotation beside a C header,** from which a tool generates the
  Faun module and the marshalling. The format says very little and rejects
  what it cannot say: callbacks, pointers C keeps after returning, structs
  that contain pointers, varargs and calls bound to one thread. A wrong
  length in an annotation is memory corruption, so only a target may supply
  one.
- **Dynamic linking first.** Importing symbols from a shared library needs
  only metadata in the executable. The Windows target already calls
  library functions. On Linux the static binary with no libc stays the
  default, and a dynamic variant is added beside it.
- **A callback becomes an event.** An adapter written once per pattern
  queues what happened, or returns from a ring buffer the program filled,
  and wakes the poller. It never calls into Faun.
- **A shared-memory region is a handle with copy-in and copy-out,** since
  Faun has no addresses.
- **A protocol needs no binding.** Wayland, X11, PulseAudio and D-Bus are
  byte protocols over a Unix socket, so a window or an audio stream on
  Linux can be Faun library code over sockets.

## Order of work

Effects that fit the routine shapes that exist come first: the
environment, the file namespace operations with positional reads, and then
UDP, resolution and connecting. Processes need the target to emit the
child side of a spawn, and come after. Audio, windows, graphics and
anything behind a C library wait for routines that return several scalars
and for calls to C symbols.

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
- **Exit.** Whether `exit!` splits into one of success or failure for
  every command target, and one with a code where codes exist. Linux and
  macOS keep 0 to 255, Windows a 32-bit code, WASI 0.2 and later only
  success or failure, and a browser or a board nothing. The built `exit!`
  takes a code.
- **Files.** Whether a subdirectory is a pure prefix on its root or a
  linear descriptor. The prefix costs a longer path per call, and it drops
  the obligation to close and a syscall. The lean is the prefix.
- **Networking.** Whether the blocking calls take an optional deadline.
  "Fetch this URL within 10 seconds" should not need a poller. As built,
  only the poller's operations take one.
- **Networking.** The peer's address from an accept, which is the first
  routine that wants two results, and parsing IPv6 text.
- **Events.** Whether a full-duplex connection splits into separately
  owned read and write halves, or one source completes with whichever of a
  send and a receive finishes first. The lean is split halves, which match
  half-close.
- **Events.** Whether each contract contributes its own source and event
  tags, so that a program's row is the union of what it uses, or one host
  type grows with each contract.
- **Events.** Cancelling an operation already in flight, such as a receive
  on an idle connection. A source that returns the resource with a
  cancelled event would cover it without a new concept.
- **Events.** Whether an entry profile, in which the host owns the loop
  and calls the program once per event, is needed at all. A browser cannot
  block, so its target would need one. Its state would have to survive
  between calls, which needs a memory design.
- **Processes.** How a spawn's result types the pipes it created. A record
  of optional pipes is awkward to match. A description whose type follows
  each choice would make an unpiped stream's field `{}`.
- **Audio.** What a static Linux binary speaks: the ALSA kernel interface,
  which works only when nothing else has the device open; the PulseAudio
  protocol over a Unix socket, which PipeWire serves; or a dynamically
  linked variant that loads a library.
- **Bindings.** Whether the callback adapters are written once in machine
  IR, which would need atomic operations and an entry point that a foreign
  thread can call.
