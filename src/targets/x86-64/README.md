# x86-64 targets

The targets `x86_64-linux` and `x86_64-windows` share one code generator.
[linux](src/linux/mod.rs) and [windows](src/windows/mod.rs) have the parts that
differ between the systems: how a program starts, the routines, and the image.
On Linux the image is a static ELF executable. On Windows it is a single `.exe`
that runs on Windows 10 or later without any other files.

## Symbols and debug information on Linux

`faun build --symbols` adds the information that profilers and debuggers read.
A build without it has none of this, and `strip` removes it from an image.

- A symbol table names every function, and each function keeps a frame pointer.
  `perf`, `gdb` and `lldb` can then walk the stack.
- DWARF gives the file and line of each function that is defined in source. A
  backtrace shows `Regex.derive () at regex.fn:29`, the debugger lists the
  source there, and `break regex.fn:29` stops at the function.
- Each instruction has the line of the expression it was generated for.
  `break regex.fn:31` stops at the first instruction for that line, `next` runs
  to the following line, and a caller's frame shows the line of its call. Code
  that was inlined from another function keeps its own lines, so a breakpoint on
  one line can stop in several functions.
- Some instructions have no line of their own: those for an operation that
  returns no value, such as a store, and jumps, returns and tail calls. They get
  the line of the instruction before them. If there is none in their block, they
  get the line of the function's first clause.
- A debugger can't show the values of variables, or tell you which function a
  piece of inlined code came from.
- Files are recorded with their directory, so the debugger can open them from
  anywhere. The standard library's files are the exception. They are recorded
  under `library/`, which is only found from a checkout of this repository.
- The debug information doesn't change the instructions, but the frame pointers
  do. Each function is a few bytes longer in a build with symbols.

`readelf --debug-dump=info,decodedline` prints this information.

## How a Windows program differs from Linux's

- The program calls functions in Windows's libraries, because the numbers of
  Windows's system calls aren't permanent. The target's Faun package splits the
  command line and turns a name into a path, in Faun.
- There are no sockets, watcher or stop requests yet.
- Files are opened beneath the working directory with `NtCreateFile`. A path
  through any link gives `Escapes`. Linux follows a link that stays beneath the
  directory.
- Names that Windows can't give a file, such as `nul.txt` or `a:b`, are
  rejected.
- The console is set to UTF-8 output while a program runs, and restored after.
  Text typed into it is read as UTF-16. A read of fewer than four bytes gets the
  console's own code page instead, because a character can take four bytes.
  Files and pipes carry any bytes in both directions.
- `--symbols` changes nothing, because the image has no symbol table.
- Programs sleep for whole milliseconds.

Programs built for Windows run only in CI's `windows` job.
