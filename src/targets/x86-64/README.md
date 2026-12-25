# x86-64 targets

Two targets, `x86_64-linux` and `x86_64-windows`, over one code generator.
[linux](src/linux/mod.rs) and [windows](src/windows/mod.rs) hold what each
system does its own way: starting a program, its routines, and the image, a
static ELF executable or one `.exe` that needs nothing but Windows 10 or later.

## Symbols and debug information on Linux

`faun build --symbols` writes what a profiler and a debugger read. A build
without it writes none of this, and `strip` removes it from an image.

- **A symbol table names every function,** and each function keeps a frame
  pointer, so `perf`, `gdb` and `lldb` walk the stack.
- **DWARF gives each function that source defines its file and line.** A
  backtrace shows `Regex.derive () at regex.fn:29`, the debugger lists the
  source there, and `break regex.fn:29` stops at the function.
- **An instruction is at the line of the expression it was written for.**
  `break regex.fn:31` stops at the first instruction written for that line,
  `next` runs to the following line, and a caller's frame shows the line of
  its call. Code the compiler inlined from another function keeps its own
  lines, so one line can stop in several functions.
- **An instruction written for no line is at the line before it.** That is
  an instruction for an operation that returns no value, such as a store,
  and a jump, a return and a tail call. One that follows nothing in its
  block is at the function's first clause's line.
- **Nothing describes a value,** or names the function inlined code came
  from.
- **A file is written with its directory,** so the debugger opens it from
  anywhere. The standard library's files are in `library/`, which is
  found only from a checkout of this repository.
- **The debug information changes no instruction.** The frame pointers do:
  a build with symbols is a few bytes longer in each function.

`readelf --debug-dump=info,decodedline` prints what was written.

## How a Windows program differs from Linux's

- **Its calls** are to functions of Windows's libraries, as Windows does not
  number its system calls permanently. The target's Faun package splits the
  command line and turns a name into a path, in Faun.
- **No sockets, watcher or stop requests** yet.
- **Files** are opened beneath the working directory by `NtCreateFile`. A path
  through any link is `Escapes`, where Linux follows one that stays beneath.
- **Names** Windows cannot give a file, such as `nul.txt` or `a:b`, are
  rejected.
- **The console** is set to UTF-8 output while a program runs, and restored
  after. What is typed into it is read as UTF-16. Reading fewer than four
  bytes at once gets the console's own code page, as a character may take
  four. A file or a pipe carries any bytes in either direction.
- **`--symbols`** changes nothing, as an image has no symbol table.
- **Sleeping** is in whole milliseconds.

Programs built for Windows run only in CI's `windows` job.
