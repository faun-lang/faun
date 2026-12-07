# Console: args, environment, standard streams, exit

**Status: partly built.** `args`, `exit!`, `stdin`, `stdout`, `stderr`,
`print!`, `println!`, `run!` and `run_stdin!` exist
(`crates/frontend/std/targets/*/host.fn`). The environment, buffering,
terminals and the exit split are proposals.

## Startup values

Startup values are read from `Host` as fields are. The target produces one
only if the program reads it, so an extra one costs nothing.

- **`args` is text**, with the program's own name first. Unix arguments are
  bytes, Windows arguments are UTF-16, and WASI 0.2 and later requires
  UTF-8. If an argument is not valid text, the program reports it on
  standard error and ends with status 1, where it first needs `args`. A
  program that never reads `args` checks nothing, so `run!` can pass `args`
  to an app that ignores it. `args` stays pure: ending the program there is
  the same kind of event as running out of memory.
- **`raw_args`, the bytes of each argument, is not offered.** It is for
  tools such as `ls` that must handle any file name, and no file with such a
  name can be opened yet. Windows has no separate arguments to give.
- **Windows quoting.** Windows passes one command line, and each program
  splits it itself. The Windows target splits it by the Microsoft C
  runtime's rules, which nearly every program uses. No other rule is
  invented.

## Environment

The environment is ambient configuration, which capabilities exist to stop.
It is a snapshot capability:

```faun
Env : [Env].(
  get : (Env, Str) -> [Found(Str), Absent]
)
```

- `host.env` is a pure selector, and `get` is pure. The snapshot is taken
  once at startup and never changes, so no `!` is needed.
- **Allowlist where a launcher exists.** A WASI runtime passes only the
  names it was told to (`--env`). A native Linux binary has no launcher, so
  its target passes the real environment. Requirement reports should still
  say "reads the environment" so that it can be audited.
- A value that is not UTF-8 reads as `Absent` through `get`. A `get_raw`
  that returns bytes can come later if it is needed.
- There is no `set!`. A child's environment is given explicitly in its
  spawn spec (see [processes.md](processes.md)).

## Standard streams

`Stdin`, `Stdout` and `Stderr` are unrestricted services, not resources.
They are granted independently: a library that logs can take `Stderr`
alone.

```faun
Stdin : [Stdin].(
  read! : (Stdin, Nat) => Result([Data(List(U8)), End], ReadError)
)

Stdout : [Stdout].(
  write! : (Stdout, List(U8)) => Result(Nat, WriteError)
)
```

`read!` returns `End` at the end of input, so the loop's exit is a tag, as
Ori proposes. Each operation has its own error row:
`ReadError : [IsADirectory, Other(Nat)]` and
`WriteError : [BrokenPipe, NoSpace, Other(Nat)]`. Neither carries
`NotFound`.

### Why are broken pipes values?

Writing to a pipe nobody reads raises `SIGPIPE` on Linux, which ends the
process by default. The Linux target ignores the signal before anything
else runs in a program that writes, so the write returns `Err(BrokenPipe)`,
as it does under WASI and Windows. That costs 25 bytes of code in every
program that writes.

- **C** keeps the default. `| head` ends a program quietly, but control
  leaves from inside a write, with no `Result` and no cleanup. That is the
  surprise control flow Faun rules out, and it would make Linux the one
  target where a write can end the program.
- **Go** splits by descriptor: a broken pipe on stdout or stderr ends the
  program, and on any other descriptor it is an error. That is consistent
  within Linux, but a write still ends the program.
- **Rust**, **Python** and **Node** ignore the signal, as Faun does. Their
  known cost is `rust-tool | head` printing "failed printing to stdout:
  Broken pipe", because each program must handle the error. Faun's runners
  handle it for the common case: a runner whose output meets `BrokenPipe`
  finishes quietly with status one.

What remains to watch:

- A program that discards its write results keeps running after its reader
  is gone, until its loop ends. A warning for a discarded write `Result`
  would catch it.
- An ignored signal is inherited, so the spawn code must restore the
  default in a child (see [processes.md](processes.md)).

### Why does the host not buffer?

Each `write!` is one `write` syscall, one `fd_write` or one `WriteFile`.
Buffering is a Faun value threaded through the program, so its cost and its
flush are visible:

```faun
out = Buffer.new(host.stdout, 65536)
out = out.put!(line)      # flushes with one write! when the buffer fills
done = out.flush!()
```

`Buffer` stores only an unrestricted `Stdout`, so it is not linear. A
buffer around a `File` is linear by containment, and must be flushed and
closed explicitly. `Buffer` is proposed.

### Windows consoles

`WriteFile` on a console handle interprets bytes in the console code page.
The Windows target sets the output code page to UTF-8 while the program
runs and restores it after, so `Stdout` stays a byte stream.

## Terminals

A separate, optional contract. A pipe has no size, and a board has no
terminal:

```faun
Terminal : [Terminal].(
  is_terminal : (Terminal, Stream) -> Bool          # startup fact, pure
  size! : Terminal => Result({columns: Nat, rows: Nat}, [NotATerminal])
  raw! : Terminal => Result(Raw, [NotATerminal, Other(Nat)])
)

Raw : [Raw(Nat)].(
  restore! : Raw => Result({}, [Other(Nat)])        # consumes
)
```

Raw mode is a resource that is not a handle. It is a change to shared state
that must be undone, so `Raw` is linear and the checker requires `restore!`
on every path. A crashed TUI that leaves the terminal in raw mode is the bug
class that RAII tries to solve implicitly.

Linux implements it with `ioctl` (`TCGETS`, `TCSETS`, `TIOCGWINSZ`), and
Windows with `GetConsoleMode` and `SetConsoleMode`. WASI and sim65 omit it.
Terminal output styling (colors, cursor movement) is bytes on `Stdout` and
belongs in a library.

## Exit

Exit statuses are less portable than they look:

- **Linux, macOS:** 0 to 255.
- **Windows:** a 32-bit code.
- **WASI 0.2+:** `result<_, _>` only. A numeric code is a later, unstable
  addition.
- **Browser, board:** nothing. The program stops.

So the proposal splits it:

```faun
exit! : (Host, [Success, Failure]) => []       # every command target
exit_code! : (Host, U8) => []                  # Unix-like and Windows targets
```

`U8` states the portable range in the type, so a code of 300 cannot wrap to
44 by accident. A program that needs `exit_code!` compiles only where exit
codes exist.

The built `exit! : (Host, U8) => []` is the second of these under the first
one's name. The split is not made.

## Runners

`run!` and `run_stdin!` are Faun code in the host module: read what the
callback's shape requires, call the pure function, print the result, and
exit. A runner is where portability pays most, because the application code
is a pure function and the runner is written once per target.
