# AArch64 macOS target

Builds a self-signed Mach-O program for Apple Silicon macOS. The program
makes its system calls itself, with `svc #0x80`. libSystem is loaded, as
every macOS program must load it, and never called.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build --target aarch64-macos examples/hello.fn -o target/hello
```

## What differs from x86-64

- Every instruction reads its operands where they are and writes its
  result anywhere, so no operand is tied to a register. Only calls, system
  calls and returns name registers.
- Each system routine is an entry of the table in
  [src/system/mod.rs](src/system/mod.rs), which builds it where the program
  calls it, during selection, from ordinary instructions around a system
  call. Registers are then allocated for it as for any code.
- Darwin reports a failed call by setting the carry, with the error's
  number in x0. A `csneg` after the call turns that into `-errno`, as Linux
  returns.
- The monotonic clock is the system counter over its frequency, read
  without a system call. Sleeping is a loop in Faun that calls `select` on
  nothing until the clock passes the deadline.
- An integer product that only a sum or difference reads is one `madd`
  or `msub`. Float products never are, since Faun rounds each float
  operation on its own.
- A choice or branch on one bit, such as a sign, tests that bit where it
  is, with `tst` and `csel` or with `tbz` and `tbnz`.
- Files open beneath the working directory by `O_RESOLVE_BENEATH`.
- Sockets are opened and then closed on `exec` by `fcntl`, since Darwin's
  `socket` and `accept` have no flag for it. Their addresses start with a
  length byte.
- The watcher is `kqueue`. Each descriptor is registered once, with
  `EV_CLEAR`.
- A program that can recurse prints `stack overflow` and ends with status
  3 where the stack runs out, from a handler on a stack of its own. Any
  other fault ends it as the fault would have.
- `--symbols` writes a symbol table, which `nm`, `sample` and `lldb` read.
- Images are whole 16 KiB pages, so their sizes say little.

## Testing on a Mac from elsewhere

The shared conformance cases run what this target builds. On an Apple
Silicon Mac they run it in place, as CI's `macos` job does, which also runs
programs through the CLI with `cargo test -p faun --test macos`. Elsewhere, `FAUN_AARCH64_RUNNER` names a
command that runs an image there, and `mac/run` copies it over ssh to the
Mac that `FAUN_MAC` names:

```sh
FAUN_MAC=mac FAUN_AARCH64_RUNNER=$PWD/crates/targets/aarch64-macos/mac/run \
  nix develop -c cargo test --release -p faun-aarch64-macos
```
