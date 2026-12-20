# x86-64 Linux target

Builds a static ELF executable for x86-64 Linux. Instruction selection,
register allocation and encoding are `faun-x86-64`'s, which any x86-64
target can use. This crate is what is Linux's own: starting a program,
its system calls, and the image.

```sh
nix develop -c cargo build --locked --release -p faun
target/release/faun build examples/hello.fn -o target/hello
target/release/faun emit target examples/hello.fn
```

## Symbols and debug information

`faun build --symbols` writes what a profiler and a debugger read. A build
without it writes none of this, and `strip` removes it from an image.

- **A symbol table names every function,** and each function keeps a frame
  pointer, so `perf`, `gdb` and `lldb` walk the stack.
- **DWARF gives each function that source defines its file and line.** A
  backtrace shows `Regex.derive () at regex.fn:29`, the debugger lists the
  source there, and `break regex.fn:29` stops at the function.
- **A function has one line,** its first clause's. Nothing describes a line
  within a function, a value, or a function the compiler inlined into
  another, so a step by line leaves the function.
- **A file is written with its directory,** so the debugger opens it from
  anywhere. The standard library's files are in `std/`, which is found only
  from a checkout of this repository.
- **The debug information changes no instruction.** The frame pointers do:
  a build with symbols is a few bytes longer in each function.

`readelf --debug-dump=info,decodedline` prints what was written.
