# x86-64 targets

Two targets, `x86_64-linux` and `x86_64-windows`, over one code generator.
[linux](src/linux/mod.rs) and [windows](src/windows/mod.rs) hold what each
system does its own way: starting a program, its routines, and the image, a
static ELF executable or one `.exe` that needs nothing but Windows 10 or later.

## How a Windows program differs from Linux's

- **Its calls** are to functions of Windows's libraries, as Windows does not
  number its system calls permanently. The target's standard module splits the
  command line and turns a name into a path, in Faun.
- **No sockets, poller or signals** yet.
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
