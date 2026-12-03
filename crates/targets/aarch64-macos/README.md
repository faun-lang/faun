# AArch64 macOS target

The Apple Silicon macOS target reads the machine IR `faun-core` lowers,
optimizes and legalizes for every target, and implements
`faun_core::targets::Target`. `src/select.rs` flattens machine-IR regions
into a target-local SSA CFG and selects instructions, as the x86-64
backend's does; the shared allocator places them in registers;
`src/select/allocate/lower.rs` lowers what it says to `AArch64`
instructions, `src/encode.rs` encodes them and `src/macho.rs` writes a
self-signed Mach-O that dyld starts. The program asks the kernel itself,
with `svc #0x80`; libSystem is loaded, as every macOS program must, and
never called.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build --target aarch64-macos crates/frontend/examples/hello.fn -o target/hello
```

## What differs from x86-64

- Every instruction reads its operands where they are and writes its result
  anywhere, so nothing is tied; only calls, the kernel's calls and returns
  name registers. A call hands its first eight values in x0 to x7 and
  answers its first eight there. x16 and x17 are kept for moves between
  memory and for addresses too far for an instruction; x18 is the
  platform's; x19 to x28, and the link register where a function calls,
  are kept for the caller in the frame, which is opened only on the ways
  through a function that need it.
- An indexed load or store reaches a base and an index, but not an offset
  besides, so selection adds the offset to the base once, where the base is
  made: a loop over a list reads `[base + 56, index, lsl #3]`.
- Float constants are written once, before the outermost loop they are in,
  by `fmov` where eight bits encode them and from a literal pool after the
  code otherwise; so is any number `movz` and `movk` would take three
  words or four for.
- A comparison only a branch reads is the branch's flags, `cbz` or `cbnz`
  where it was with nought, `tbz` or `tbnz` where it took one bit out, and
  `tst` where it was below a power of two. Multiplying by a number of the
  shape `2^n`, `2^n + 1` or `2^n - 1` is shifts and sums.
- The natural runtime's digit runs are loops of their own, the carry kept
  in the flags by `adcs` and `sbcs`.
- Darwin answers a failed call by setting the carry, with the error's
  number in x0, which is made `-errno` as Linux answers. The monotonic clock
  is the system counter over its frequency, read without asking the kernel;
  sleeping is `select` on nothing until the clock passes the deadline.
  Files open beneath where the program runs by `O_RESOLVE_BENEATH`.
- Sockets are Darwin's, opened and then closed on `exec` by `fcntl`, which
  Darwin's `socket` and `accept` have no flag for, their addresses laid out
  with a length byte first. The poller is `kqueue`: the shared bookkeeping in
  `hosts/common.fn` says what to do next, and the host registers each
  descriptor for one report with `EV_ONESHOT` and reads what `kevent`
  answers. The core's poller routines lower to `kevent` here.
- A program whose calls can go round says `stack overflow` and ends with
  status 3 where the stack runs out, from a handler on a stack of its own;
  any other fault ends it as the fault would have.
- `--symbols` writes a symbol table, which `nm`, `sample` and `lldb` read.
  Images are whole 16 KiB pages, so their sizes say little.

## Measured, 2026-12-02

On an M4 MacBook Air, macOS 15.6, against the C twins built there with
Apple clang 17 `-O3`, by `mac/suite.py`. Instructions are at the x86 sizes
the ratchet uses, but for crc32 and queens, run at 2^16 bytes and 10 so as
to be told from the process starting; cycles are at about ten times those
sizes, best of five. Each count is less what a program doing nothing takes,
mostly dyld. Beside them are x86-64 Faun's instructions and its ratio to
the gcc twins, from [the standings](../../../ratchet/standings.md).

| Program        | Instructions | vs C | x86-64 | vs C | Cycles vs C |
| -------------- | ------------ | ---- | ------ | ---- | ----------- |
| binary-trees   | 187M         | 0.20 | 226M   | 0.34 | 0.31        |
| checksum       | 41.5M        | 0.03 | 40.7M  | 0.39 | 0.11        |
| collatz        | 12.8M        | 0.96 | 13.8M  | 1.55 | 1.40        |
| crc32          | 0.9M         | 0.05 | 154K   | 0.44 | 0.19        |
| fannkuch-redux | 35.0M        | 3.14 | 41.7M  | 3.56 | 1.91        |
| fasta          | 62.2M        | 0.16 | 68.9M  | 0.57 | 0.25        |
| gzip           | 275M         | 3.94 | 308M   | 3.77 | 2.40        |
| inflate        | 48.6M        | 2.88 | 55M    | 2.92 | 2.45        |
| k-nucleotide   | 26.8M        | 2.85 | 31M    | 3.47 | 2.18        |
| mandelbrot     | 47.4M        | 0.85 | 60.9M  | 0.96 | 0.64        |
| md5            | 57.7M        | 1.17 | 69M    | 2.24 | 1.14        |
| n-body         | 174M         | 1.84 | 215M   | 1.58 | 1.16        |
| perft          | 635M         | 10.5 | 845M   | 11.1 | 22.1        |
| pidigits       | 29.7M        | 2.34 | 29.9M  | 2.28 | 3.04        |
| png            | 322M         | 3.63 | 387M   | 3.47 | 3.24        |
| queens         | 33.1M        | 2.40 | 7.96M  | 3.06 | 1.64        |
| sha256         | 120M         | 2.27 | 152M   | 2.26 | 2.00        |
| sieve          | 35.7M        | 3.51 | 34.8M  | 2.91 | 2.20        |
| sort           | 90.2M        | 2.47 | 98.3M  | 1.84 | 1.61        |
| spectral-norm  | 58.3M        | 1.60 | 94.2M  | 1.04 | 1.78        |
| geometric mean |              | 1.23 |        | 1.76 | 1.31        |

The C twins read and write through libSystem's stdio and allocate through
its malloc, slower than glibc's, which flatters checksum, fasta, crc32 and
binary-trees here. What perft and pidigits spend is the natural numbers the
programs make, as on x86-64.

## Testing on a Mac from elsewhere

The shared conformance cases run what this target builds. On an Apple
Silicon Mac they run it where they are; elsewhere, `FAUN_AARCH64_RUNNER`
names a command that runs an image there, and `mac/run` copies it to the
Mac `FAUN_MAC` names over ssh:

```sh
FAUN_MAC=mac FAUN_AARCH64_RUNNER=$PWD/crates/targets/aarch64-macos/mac/run \
  nix develop -c cargo test --release -p faun-aarch64-macos
python3 crates/targets/aarch64-macos/mac/suite.py --host mac --timing
```
