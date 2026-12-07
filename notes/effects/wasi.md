# What to take from WASI

**Status: background.** Faun's `wasm32-wasi` target imports
`wasi_snapshot_preview1`. WASI has already worked through most of the
questions these notes ask, so this note records what Faun takes from it and
what it leaves.

## Lineage

WASI's capability model comes from Capsicum (2010) through CloudABI (2014).
Capsicum's capability mode removes global namespaces: a process acts only
through descriptors it already has, and a path is resolved relative to a
directory descriptor and may not escape it. WASI preview 1 (2019) kept that
as _preopened_ directories, in a C ABI of integers and pointers into linear
memory.

WASI 0.2 (2024) replaced the C ABI with the component model. Its interface
language, WIT, has records, variants, lists, strings and _resources_ passed
as `own<T>` or `borrow<T>` handles. A _world_ names the set of imports and
exports a component needs.

WASI 0.3 (2026) moved async into the component model as `async func`,
`stream<T>` and `future<T>`, and removed `wasi:io`, whose `pollable`
resources composed badly when components were chained. `connect` became one
async call, and directory listing became a stream.

## What Faun takes

- **Capabilities as values, rooted directories as the filesystem.** Faun's
  `Files` follows the Capsicum, CloudABI and WASI line, and the Linux target
  does the same with `openat2`.
- **Typed resources with owned and borrowed handles.** WIT's `own<T>` and
  `borrow<T>` are Faun's consume and borrow, written at the interface where
  Faun infers them. When a call crosses into a WASI component, Faun's
  inferred disposition must agree with the WIT signature, and the target's
  package is where that agreement is checked.
- **Worlds as named requirement sets.** A WASI world is a constraint alias
  over the host: `Cli(h) = where ...`. Requirement inference already
  computes the world a program needs. Publishing it is the missing
  "authority manifest".
- **Error enums per interface.** `wasi:filesystem` and `wasi:sockets` each
  have their own `error-code`. This matches tag rows per operation.
- **Interfaces split by what a launcher grants.** Clocks, random, filesystem
  and sockets are separate imports, so a component that never imports
  sockets cannot use the network. Faun gets the same property from
  structural requirements.

## What Faun leaves

- **Rights bitmasks.** Preview 1 gave every descriptor a pair of 64-bit
  rights masks. They were hard to use, runtimes largely ignored them, and
  0.2 did not carry them forward. Faun splits authority by _type_ (`ReadDir`
  versus `Dir`), not by bits on a handle.
- **Descriptor numbers and seek state.** Preview 1 kept POSIX's integer
  descriptors and a cursor per descriptor. Faun's resources are opaque, and
  positional reads (`read_at!`) avoid cursor state where random access is
  wanted.
- **Async as the base layer.** WASI 0.3 is async-first because its hosts
  are servers and browsers that must multiplex, and because component
  composition needs a shared scheduler. Faun keeps a blocking core, which
  serves batch programs and small targets, and a host-driven reactor for
  multiplexing (see [events.md](events.md)). A 0.3 target can implement the
  reactor on `future` and `stream`.
- **Traps for host failures.** Faun's host calls return `Result`. A
  contract violation is a compile error, and a host failure is a value.

## The Faun WASI target over time

- **Now:** preview 1, which is a C ABI, fits a first-order language, and
  runs on every runtime.
- **Next:** a component target (`wasm32-wasip3` or later) that emits a
  component and imports 0.3 interfaces. Faun lists map onto `list<u8>`,
  closed tag rows onto `variant`, and resources onto `own` and `borrow`.
  Strings are already UTF-8, which matches WIT's `string`.
- **Always:** the WASI target adapts Faun's portable contracts to WASI. It
  is not a second design. If a WASI interface cannot meet a Faun contract
  (0.2 and 0.3 have no process spawning, for example), the target omits
  that contract.

## Sources

- [WASI 0.3 release notes](https://wasi.dev/releases/wasi-p3)
- [WASI roadmap](https://wasi.dev/roadmap)
- Lin Clark, "Standardizing WASI: A system interface to run WebAssembly
  outside the web", Mozilla Hacks, March 2019
- Robert Watson et al., "Capsicum: practical capabilities for UNIX", USENIX
  Security 2010
