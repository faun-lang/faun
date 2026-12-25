# Effects and resources

## Effects

- End a function's name with `!` if it does input or output, or if it calls
  another function with a `!`. Its type uses `=>` instead of `->`, as in
  `greet! : Host => {}`. Such a function is called an effect.
- Pure code cannot call an effect. So `map(words, shout!)` is rejected, since
  `map` may call its function in any order or not at all.
- A program needs an effect to read anything from outside, including its
  arguments and the clock.
- An effect may take an effectful callback, `each!(words, |word|
  host.println!(word))`. Its parameter's type has `=>` and its name a `!`.
  `each!` discards the callback's result. Use
  `chunks.try_each!(|chunk| file.write!(chunk))` to stop at the first write
  error and return it. The caller still closes the file.

Calls with a `!` and uses of `?` run left to right, inner first. They may stand
anywhere in an expression except where they might be skipped: to the right of
`&` or `|`, whatever their type, and in a guard. An effect alone on a line
discards its result, and discarding a `Result` is a warning. Write
`_ = call!()` to show that you meant to.

## Host and capabilities

`main!` is passed the program's `Host`. It returns `[]`, a type with no values,
so every path must end in `exit!`, a runner or another call that never returns.
A runner calls a pure function with the program's input, prints what it returns
and exits:

```ruby
main!(host) -> host.try_run_stdin!(total)

total : {stdin: List(U8), *} -> Result(Nat, _)
total({stdin, *}) -> (
  text = Str.from_utf8(stdin)?
  numbers = text.lines().try_map(Nat.from_str)?
  Ok(numbers.sum())
)

expect total({stdin: "1\n20\n".to_utf8()}) == Ok(21)
```

| Runner           | The function is passed | An `Error` it returns                               |
| ---------------- | ---------------------- | --------------------------------------------------- |
| `run!`           | `{args}`               | is printed like any value, with status 0            |
| `run_stdin!`     | `{args, stdin}`        | is printed like any value, with status 0            |
| `try_run!`       | `{args}`               | goes to standard error as `error: …`, with status 1 |
| `try_run_stdin!` | `{args, stdin}`        | goes to standard error as `error: …`, with status 1 |

`args` is a `List(List(U8))` that starts with the program's name, and `stdin` a
`List(U8)`. A program with more to do calls the host's methods itself:

```ruby ignore
main!(host) -> (
  host.println!("${host.args!().size()} arguments")
  host.exit!(0)
)
```

To ask a question, print it and read one line. `Ok(End)` means that the input
has ended, so there will be no reply:

```ruby
import faun.host {Host}

confirm! : (Host, Str) => Bool
confirm!(host, question) -> (
  host.print!("${question} [y/n] ")
  host.stdin.read_line!() is Ok(Line(answer)) else return False
  answer.trim() == "y"
)
```

[A quiz](../../examples/quiz.fn) asks several, and asks again where the answer
is not a number.

- The host's fields and methods have [pages](https://faun-lang.org/host/) of
  their own, which say what is only on some targets.
- `main!` needs no signature. Import `Host` only to pass it on.
- Capabilities are fields of the host, such as `host.stdout` and `host.files`.
  Anything the host does is a `!` method, such as `host.args!()`, which reads
  the arguments.
- A program can use only the capabilities it was passed. Their constructors are
  private to the target, and importing one grants nothing. A library that is
  passed only `Stdout` cannot open a file. `host.files` reaches only what is
  beneath the working directory, so opening `/etc/passwd` or `../x` returns
  `Error(Escapes)`.
- Pass a function only the capabilities it needs, as in
  `copy!(host.files, host.stdout)`. The cost is that every call on the way has
  to pass them on.

A program that runs out of memory exits with status 2, and one that runs
out of stack with status 3 ([memory](../memory.md)). On WASI the engine ends
a program that is out of stack, with a message of its own.

A target omits what it cannot do, and a program that needs it is rejected
when compiled. [Targets](../targets.md) says how a host is supplied, and
[the host API](host.md) why each contract has its shape.

## Resources

An `InputFile` is a resource. Code that opens one must close it or return it
exactly once on every path. The checker rejects a dropped file, a use after
closing, and a `?` that would leave a file open.

- You don't write anything about borrowing, because the compiler reads each
  function's body. A function that only reads or writes a file borrows it. A
  function that closes or returns it on every path takes it.
- Whether a function borrows or takes a file is part of its interface, though
  its signature does not show it. A library breaks its callers if it starts
  closing a file it used to borrow, or stops closing one. It also breaks them if
  it starts using a file after passing it to a callback, or adds a resource to a
  sealed type.
- `close_after!` closes a resource once a function has used it, whatever
  the function returned, so the function can return early with `?`:

  ```ruby
  import faun {close_after!}
  import faun.host {Files, IoError}

  first_line! : (Files, Str) => Result(Str, IoError)
  first_line!(files, path) -> close_after!(files.open!(path)?, |file| (
    lines = file.read_lines!()?
    lines.first().set_error(Malformed)
  ))
  ```

  It returns the function's error. If only closing failed, it returns that
  error. The function cannot close or return the resource itself.
- Without `close_after!`, close the file before applying `?`. Keep both results,
  as in `read = file.read_all!()` and `closed = file.close!()`, and then apply
  `?`.
- A value that contains a resource is a resource too, such as a
  `List(InputFile)`.
- An arm or a clause with `_` has no resource to close if only an `Error` can
  reach it. For example, `_ then …` after `Ok(file) then …` has no file to
  close.
- A record update moves the fields it keeps. Close a resource before
  replacing the field that contains it, as in `{file: next, *log}`.
- A type is a resource because a target's `close!` or `release!` consumes
  it. Capabilities are not resources, and are copied freely.

## `dbg`

`dbg(value)` returns `value`. In `faun run` and `faun test` it also
writes the source location, expression and value to standard error, and then
the small locals that the expression reads: numbers, short strings, and values
of a declared type whose constructors all have no fields. It doesn't show a
local whose type the function leaves open. In a program from `faun build` it
writes nothing. The compiler warns about every call, so that none is left in.

```text
[main.fn:2] sum + x * 2 = 6  (sum = 2, x = 2)
```

Pure code can call `dbg`. The compiler may skip or combine pure
expressions, so the number of lines printed can vary. Use an effect
when the output is part of the program's behaviour.

## Why?

- **Why `!` and `=>`?** The `!` shows an effect where it is called. A
  callback's type has no name to mark, so the arrow shows it there.
- **Why one mark, and not a set of effects in each type?** If types listed
  effects, a new effect in one function would change the signature of every
  caller. The capabilities passed to a function already show what it can reach.
- **Why no handlers, monad or `async`?** Each needs functions stored as
  values ([functions](functions.md#why-are-functions-never-stored)).
- **Why no destructors?** Closing can fail and can be done more than one way. A
  destructor would be a hidden call with nowhere to put its error, which
  `close_after!` returns. Memory is freed implicitly because that cannot fail
  and runs no code.
- **Why does `?` close nothing?** An early return would then hide effects.
- **Why does a failed `println!` end the program?** It returns `{}`, and
  exits with status 1 where its output cannot be written. If it returned a
  `Result`, every program would have to handle it, even hello world. Use
  `host.stdout.write!` to see the failure.

## Open questions

- **Calling C.** A binding would be trusted code in a target, generated from
  a small annotation beside a header. Faun source would see no pointer.
- **Concurrency.** Code that runs at once could exchange only values, or
  resources passed whole. With nothing shared, it would need no locks. Waiting
  for many sockets at once already works, as in the
  [poller](../../examples/libraries/poller/README.md).
