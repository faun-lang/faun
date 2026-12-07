# Roadmap: which host effects to add next

**Status: proposal.** What the host modules
(`crates/frontend/std/targets/*`) have of the other notes' proposals, and
the order to add the rest in.

## What is built

- **Authority as a value.** `Host` has a private constructor, each target
  mounts its own host module at `std.host`, and what a program starts with
  is read only if the program asks for it.
- **Weak primitives in the host, loops in Faun.** `write_all!`,
  `read_to_end!` and the runners are Faun code, shared by every target in
  `targets/shared`.
- **Linearity.** The compiler infers borrow and consume. It rejects a
  dropped resource, a resource used twice, and `?` while a resource is held.
- **Bytes passed without copying**, both into a write and out of a read.
- **Confinement.** Linux opens files with `openat2` and `RESOLVE_BENEATH`,
  WASI uses its preopens, and Windows opens beneath a directory handle.
- **Streams and files** on every target with an operating system, with
  per-operation error rows. [console.md](README.md#startup-values-and-standard-streams) has the decisions.
- **Entropy and both clocks** on Linux, macOS, Windows and WASI. The
  [README](README.md#clocks-and-entropy) has the decisions.
- **TCP serving, a `Watcher` and `Signals`** on Linux and macOS, with the
  poller and an HTTP server as libraries over them. See
  [network.md](README.md#networking) and [events.md](README.md#events).
- **Routines declared by each target's package.** The compiler reads how to
  call a routine from its signature. See
  [adding a target](../machine/adding-a-target.md).
- **A test of each shared tier's types.** `crates/cli/tests/host-surface/`
  writes every method's type, and each target checks the tiers it
  implements.

### What did the first fixes decide?

- `exit!` takes a `U8`. Linux keeps only the low 8 bits of a status, so a
  `Nat` status of 256 reported success. The cost is a real modulo where a
  status is computed from a `Nat` and the machine tier cannot see the guard
  that bounds it. The split into success-or-failure and `exit_code!` is not
  made (see [console.md](README.md#startup-values-and-standard-streams)).
- `read!` returns `[Data(List(U8)), End]`. An empty list at the end of input
  could not be told apart from a read of zero bytes.
- `close!` returns `Result({}, CloseError)`. A number that is always zero
  says nothing.
- A stream's `read!` or `write!` cannot meet `NotFound` or `NotEmpty`, so
  each operation has its own row: `OpenError`, `ReadError`, `WriteError` and
  `CloseError`. Tag rows join where `?` meets them, so callers lose nothing.
  `IoError` is their union for a program's own signatures.
- Linux opens every file with `O_CLOEXEC`. Otherwise every open file leaks
  into every child once processes exist.

## Effects to add next

The ordering principle: first the effects that fit the routine shapes that
exist, then the ones that need new shapes.

**Filling a buffer and parsing it in Faun covers structured results.**
Linux's `statx` and `getdents64`, and WASI's `path_filestat_get` and
`fd_readdir`, all write a struct or a run of records into caller memory.
That is the shape `read!` uses. Each target's `system.fn` parses its own
layout.

### 1. Environment

- **Shape:** a byte at a time, as the arguments are read. On Linux the
  environment follows `argv` on the startup stack. WASI has
  `environ_sizes_get` and `environ_get`, which mirror its argument calls.
- **API:** `host.env`, with a pure `get` (see [console.md](README.md#startup-values-and-standard-streams)). It
  is produced only if read, as `args` is.

### 2. File namespace operations

- **Shapes:** a name and scalars that return a status, as `open!` does, for
  `make_dir!`, `remove!` and `rename!`. A filled buffer for `stat!` and
  `list!`.
- **Linux:** `mkdirat`, `unlinkat`, `renameat2`, `statx` and `getdents64`,
  all relative to the root descriptor. **WASI:** `path_create_directory`,
  `path_unlink_file`, `path_remove_directory`, `path_rename`,
  `path_filestat_get` and `fd_readdir`.
- Positional `read_at!` and `write_at!` come with them, and `File` splits
  into `Reader`, `Writer` and `File` (see [files.md](README.md#files)).
- **Why:** these allow real tools: a `find`, a `du`, a static site
  generator, and the atomic `write_file!` helper.

### 3. Connecting, resolution and UDP

Outbound TCP reuses the socket routines that serving has. Resolution on
Linux is Faun code over UDP, so UDP comes first (see
[network.md](README.md#networking)). `accept!` returning the peer's address is the
first case that wants two results, and filling a buffer with the `sockaddr`
covers it.

### 4. Processes (Linux first)

- **New target work:** the child side of `clone3` runs between the clone
  and `execve`, and the target has to emit it directly.
- **Shape:** `Child` is a pidfd, which makes `wait!` and `kill!` ordinary
  descriptor calls and lets a watcher wait on a child (see
  [processes.md](README.md#processes)).
- The `run!` form, which collects stdout and stderr, comes first. It needs
  `poll` inside the host routine, which is a small, contained use of it.

### 5. The reactor entry profile

The poller is a library and a batch `main!` uses it. The entry profile
(`init!`, `handle!`, `finish!`) waits until the memory design for state that
survives activations is settled (see [events.md](README.md#events)).

### Later

Audio, windows and graphics, and anything behind a C library, wait for the
structural steps below.

## Structural steps, in order

1. **Routines that return several scalars.** A routine returns one number,
   or a filled list beside a number. Filling a buffer covers most other
   cases. Several scalars cover the rest cleanly, and the C binding layer
   needs the same for out-parameters (see [bindings.md](README.md#bindings-to-c-libraries)).
2. **A conformance test per contract.** The same Faun program runs on every
   target that claims a contract, and the outputs must agree. The
   host-surface test checks types only.
3. **Calling C symbols, then dynamic linking**, when the first library
   binding needs them.
