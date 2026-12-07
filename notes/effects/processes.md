# Processes

**Status: brainstorm.** Nothing is built. Ori's notes put child processes
after files and networking.

## Goals

- **Spawn from a complete, explicit description.** Nothing is inherited
  unless the description says so: no environment, no working directory, no
  open descriptors.
- **A child is a linear resource, and so is a pipe.** Reaping is an explicit
  `wait!`, never a finalizer.
- **No `fork`.** It cannot be implemented on Windows, WASI or the browser,
  and it duplicates Faun's heap and linear resources. Every platform has a
  spawn in the style of `posix_spawn`.
- **"Run this and collect its output" must not deadlock** and must not need
  the reactor.

## The spec

A spawn spec is an ordinary Faun record. Its defaults come from a builder
function, since there are no default arguments:

```faun
Spec : {
  program: Program,
  args: List(Str),
  env: List((Str, Str)),        # the child's whole environment; empty by default
  dir: [Inherit, In(Dir)],      # the child's starting directory
  stdin: [Null, Pipe, Inherit(Stdin)],
  stdout: [Null, Pipe, Inherit(Stdout)],
  stderr: [Null, Pipe, Inherit(Stderr)],
}
```

- **`Program` is a value derived from a capability, not a string.** A
  lookup on `PATH` depends on the ambient environment, so it is an explicit
  operation: `processes.find!(name) -> Result(Program, [NotFound])` searches
  the `PATH` the target was granted. `processes.at(dir, name)` names a
  binary inside a directory capability the program already has. Either way,
  the authority to run programs is visible.
- **`Inherit` carries the parent's stream capability**, so a library that
  cannot write to stdout cannot give a child permission to either.
- **`args` quoting on Windows.** The target joins the list into one command
  line by the Microsoft C runtime's rules. That is correct for nearly every
  program, and documented as a host property for the rest (`cmd.exe` and
  batch files parse differently).

## API

```faun
Processes.spawn! : (Processes, Spec) => Result(Child, SpawnError)

Child : [Child(Nat)].(
  wait! : Child => Result(Exit, [Other(Nat)])        # consumes
  kill! : Child => Result({}, [Other(Nat)])           # borrows; wait! still required
)

Exit : [Exited(U32), Signaled(U8)]
SpawnError : [NotFound, Denied, NotExecutable, Other(Nat)]
```

- `Exited(code)` is portable. `Signaled` happens only on Unix targets, but
  it is in the row everywhere, so a program that matches exhaustively is
  portable. A Windows target never produces it.
- **Pipes are separate linear resources**, so they can be closed
  independently. The obvious spelling is for `spawn!` to return a record,
  `{child, stdin, stdout, stderr}`, where each pipe field is
  `[Piped(PipeWriter), NotPiped]`. That is awkward to match. The alternative
  is a spec whose type follows the choice: `Spec(i, o, e)`, where choosing
  `Pipe` for stdout makes the result's `stdout` a `PipeReader`, and choosing
  `Null` makes it `{}`. Structural records could carry this, with each
  stdio choice as its own type and not a tag in a sum. **Open.**

## The common case: run and collect

Reading a child's stdout and stderr with blocking reads, one after the
other, deadlocks as soon as the child fills the other pipe. The fix belongs
in the host, because only the host can wait on two descriptors at once
without a reactor:

```faun
Processes.run! : (Processes, Spec, List(U8)) => Result(Output, SpawnError)
Output : {exit: Exit, stdout: List(U8), stderr: List(U8)}
```

`run!` writes the given stdin, drains both outputs with `poll`, `ppoll` or
overlapped I/O, and reaps the child. Nothing linear escapes, so it is the
friendliest API for scripts. It is Rust's `Command::output` with stdin
included and no background thread.

## Linux mapping

- **Spawn:** `clone3` with `CLONE_VFORK | CLONE_VM | CLONE_PIDFD`, then
  `execve`. vfork semantics avoid copying the address space, and with no
  libc there is no `atfork` state. The child side of the clone only
  rearranges descriptors (`dup3`, `close_range`) and calls `execve`, and the
  target emits that code directly.
- **`SIGPIPE`.** A Faun program that writes ignores `SIGPIPE`, and an
  ignored signal is inherited across `execve`. The child side of the clone
  restores the default before `execve`, so a C program started from Faun
  still ends quietly under `| head` (see
  [console.md](console.md#why-are-broken-pipes-values)).
- **`Child` is a pidfd.** That makes it a descriptor like any other: `wait!`
  is `waitid(P_PIDFD, ...)`, `kill!` is `pidfd_send_signal`, and a watcher
  can wait on a child's exit as it waits on a socket. There is no `SIGCHLD`
  handler and no global reaping.
- The program is resolved relative to a directory descriptor with
  `execveat`, which keeps `Program` relative to a capability.

## Other targets

- **macOS:** `posix_spawn`. The child is a pid, and a watcher waits on it
  with `kqueue`'s `EVFILT_PROC`.
- **Windows:** `CreateProcessW` with an explicit handle list. The child is a
  waitable process handle.
- **WASI, browser, sim65:** no processes, so the contract is omitted. A
  browser Worker is not a process.

## Replacing the program

`exec!` replaces the current program, so its success type is the empty `[]`:

```faun
exec! : (Host, Spec) => Result([], SpawnError)
```

It returns only on failure. No linear resource may be live at the call, as
at `exit!`: a branch that never returns must consume what it has, as a
`return` must. It is a Unix-only contract, useful for wrappers and shells.

## Parallelism

Processes give coarse parallelism with no new language semantics. Each
child has its own heap and `Host`, and talks through pipes. A future
`worker` contract could spawn the _same_ program at another entry point,
with a typed channel in place of bytes, over the processes contract.
Shared-memory threads remain out of scope, as in Ori.
[Concurrency](../concurrency.md) proposes that worker as a thread, with
nothing shared.
