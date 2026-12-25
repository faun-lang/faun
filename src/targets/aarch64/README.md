# AArch64 macOS target

This crate builds a self-signed Mach-O program for macOS 15.4 or later on Apple
Silicon. The program makes its system calls directly, with `svc #0x80`. It also
loads libSystem, as every macOS program must. A program that opens a window
calls functions of the Objective-C runtime, Core Foundation, Core Graphics and
libSystem, and uses AppKit's classes through the runtime. dyld writes the
addresses of these functions to a table in `__DATA` when it loads the
libraries.

```sh
cargo build --locked --release -p faun
target/release/faun build --target aarch64-macos examples/hello.fn -o target/hello
```

## What differs from x86-64

- An instruction can write its result to a different register than its
  operands, so no operand is tied to the result. Only calls, system calls and
  returns need particular registers.
- The table in [src/system.rs](src/system.rs) has a function for each system
  routine. During selection, it builds the routine where the program calls it,
  from ordinary instructions around a system call. Registers are then
  allocated for it as for any code.
- When a system call fails, Darwin sets the carry flag and returns the error
  number in x0. A `csneg` after the call turns that into `-errno`, which is
  what Linux returns.
- The monotonic clock divides the system counter by its frequency, so it needs
  no system call. A sleep is a loop in Faun that calls `select` without any
  descriptors until the clock passes the deadline.
- If only a sum or difference reads an integer product, the two become one
  `madd` or `msub`. The compiler doesn't combine a float product and sum,
  because Faun rounds each float operation separately. Only a call to `fma`
  compiles to a fused instruction.
- A choice or branch on one bit, such as a sign, tests that bit directly, with
  `tst` and `csel` or with `tbz` and `tbnz`.
- To call a library function listed in [src/import.rs](src/import.rs), the
  program loads its address from the table and jumps to it with `blr`. The
  integers are in registers from x0 and the floats in registers from d0. An
  image loads only the libraries that it needs, so a program without windows
  loads only libSystem. Windows are AppKit's, and the Faun code that uses them
  is in `library/targets/aarch64-macos/windows.fn`.
- `O_RESOLVE_BENEATH` keeps the files a program opens beneath its working
  directory.
- `fcntl` marks each socket to be closed on `exec` just after it is opened,
  since Darwin's `socket` and `accept` have no flag for this. Socket addresses
  start with a length byte.
- The watcher is a `kqueue`. Each descriptor is registered once, with
  `EV_CLEAR`.
- If a program that can recurse runs out of stack, a signal handler with its
  own stack prints `stack overflow` and exits with status 3. After any other
  fault, the handler lets the signal end the program as usual.
- `--symbols` writes a symbol table, which `nm`, `sample` and `lldb` read.
- The code and the data in an image are each rounded up to whole 16 KiB pages,
  so a small change often doesn't show in the image's size.

## Testing

The shared conformance cases need an Apple Silicon Mac. CI runs them in its
`macos` job, which also runs programs through the CLI with
`cargo test -p faun --test macos`.
