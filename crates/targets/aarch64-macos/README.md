# AArch64 macOS target

Builds a self-signed Mach-O program for Apple Silicon macOS. The program
makes its system calls itself, with `svc #0x80`. libSystem is loaded, as
every macOS program must load it, and never called.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build --target aarch64-macos crates/frontend/examples/hello.fn -o target/hello
```

## What differs from x86-64

- Every instruction reads its operands where they are and writes its
  result anywhere, so no operand is tied to a register. Only calls, system
  calls and returns name registers.
- Darwin reports a failed call by setting the carry, with the error's
  number in x0. The target turns that into `-errno`, as Linux returns.
- The monotonic clock is the system counter over its frequency, read
  without a system call. Sleeping is `select` on nothing until the clock
  passes the deadline.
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

## Measuring

`mac/suite.py` builds the ratchet's suite for this target, runs it on a
Mac over ssh beside the C twins built there with Apple clang `-O3`, and
checks each output against the x86-64 build's. Each count is less what a
program doing nothing takes, which is mostly dyld.

The C twins read and write through libSystem's stdio and allocate through
its malloc, which are slower than glibc's. That flatters Faun on programs
that mostly read, write or allocate.

## Testing on a Mac from elsewhere

The shared conformance cases run what this target builds. On an Apple
Silicon Mac they run it in place. Elsewhere, `FAUN_AARCH64_RUNNER` names a
command that runs an image there, and `mac/run` copies it over ssh to the
Mac that `FAUN_MAC` names:

```sh
FAUN_MAC=mac FAUN_AARCH64_RUNNER=$PWD/crates/targets/aarch64-macos/mac/run \
  nix develop -c cargo test --release -p faun-aarch64-macos
python3 crates/targets/aarch64-macos/mac/suite.py --host mac --timing
```
