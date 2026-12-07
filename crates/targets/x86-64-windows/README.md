# x86-64 Windows target

Builds a console program as one `.exe` that needs nothing but Windows 10 or
later. The code generator is `faun-x86-64`, which the Linux target shares.
This crate is what is Windows's own: starting a program, its calls into
Windows, and the image.

Linux numbers its system calls permanently and Windows does not, so a
program calls the functions of Windows's libraries. What can be Faun is
Faun: the target's standard module splits the command line, which Windows
passes as one string of UTF-16, and turns a name into a path.

```sh
nix develop -c cargo run -- build --target x86_64-windows \
  crates/frontend/examples/hello.fn -o hello
nix develop .#windows --command cargo nextest run -p faun --test windows \
  --run-ignored all
```

The second command runs the tests in Wine. CI runs them on Windows, and
that result is the one that counts: Wine follows a link where Windows
rejects it, and does not always report that a stack ran out.

## How a program differs from Linux's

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
