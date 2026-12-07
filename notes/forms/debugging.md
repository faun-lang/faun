# Debugging

This note owns `dbg`: what it returns, when it writes, the `--debug` flag
that asks it to, and why it is the one place pure code writes anything.

## `dbg`

`dbg(value)` returns `value`. In a build with `--debug`, it also writes
`value` to standard error, after its source position and the expression it
was passed:

```ruby
square : Nat -> Nat
square(n) -> dbg(n) * n

main!(host) -> (
  host.println!(dbg(square(3)).to_str())
  host.exit!(0)
)
```

`faun run --debug square.fn` writes to standard error:

```text
[square.fn:2] n = 3
[square.fn:5] square(3) = 9
```

and `9` to standard output.

- **The argument must have a `to_str`.** That is checked with `--debug` or
  without, so a program that builds one way builds the other.
- **`dbg` is not an effect,** so it may stand anywhere a value may: inside
  an argument, an operand, a guard, a lambda, a constant or an `expect`.
  Nothing that calls it becomes an effect.
- **It may stand on a line of its own,** as an effect may and no other
  value may.
- **`dbg` is a name in the prelude, not a keyword.** A local binding may
  shadow it, and a module that defines its own `dbg` is rejected.

## `--debug`

`faun run`, `faun test` and `faun build` take `--debug`, and `dbg` is all
that the flag changes. Without it, each `dbg(value)` is `value` after
type-checking. There is no debug build and release build: the compiler
optimizes the same way with or without the flag.

## Best effort

What `dbg` writes is a help, and promises nothing. A program's meaning is
what it returns and what its effects do ([computation](../computation.md)),
and `dbg` is neither. A `dbg` writes at most once each time its argument is
evaluated, and the compiler may evaluate it less often than the source
reads, or not at all:

- A `dbg` whose result nothing needs may be omitted with the work around
  it, as any unneeded pure work may.
- A `dbg` in a constant writes when the constant is evaluated.
- Two `dbg`s of the same expression, or one in a call lifted out of a walk,
  may write once.
- Where the compiler chooses the order in which two pure parts are
  evaluated, it chooses the order in which their `dbg`s write.

A program that reads what `dbg` writes to decide anything has a bug.

## Rationale

### Why a `dbg` pure code may call?

Printing is how most debugging is done, and it is usually wanted deep in
pure code: inside a walk, an argument or a constant. Every alternative
requires the program to change shape: pass the host down, name each
definition on the path with `!`, and lift each print out of its argument
onto a line of its own. That is a rewrite of the code being examined, done
to examine it, and undone after. `dbg` is the one hole in purity, kept
small: it returns what it was passed, so nothing that reads its result can
detect it.

### Why not an effect, written or inferred?

An effect is rejected inside an argument, on the right of `&` or `|`, in a
lambda and in a constant, which are the places `dbg` is most wanted. An
inferred effect, colouring every definition that reaches a `dbg`, would
raise those errors in code nobody touched, and would stop the compiler
treating the constants it reaches as constants. It would also make `!` mean
less: a definition without one could then write.

### Why a flag, and not a debug build?

In other languages a debug build buys a fast compile, checks that panic,
and code a debugger can step through. Faun has none of those to buy: a
compile takes tens of milliseconds, there are no panics
([anti-features](../anti-features.md)), and there is no debugger. `dbg` is
all that a debug build would contain, so a flag for it is all there is.

### Why best effort, and not every `dbg` written as it reads?

A promise that each `dbg` writes once each time it is reached would make
`dbg` an effect to every pass: no constant containing one could be
evaluated at compile time, no call containing one lifted, no unneeded one
omitted. That is a cost on the optimizer for something that should not
change a program's meaning. Haskell's `Debug.Trace` makes the same choice.
Its lesson is to say so plainly, since a missing print costs a programmer
time only when it was expected.

### Why stripped without `--debug`, and not rejected in a build?

A `dbg` left in a program costs nothing without `--debug`, so a build
without it need not reject one. Each one left in gets a
[warning](../lints.md), which says that `--debug` writes it.

## Related

- [Computation](../computation.md): purity, and the pure work that may be
  left out
- [Effects](effects.md): `!`, `Host`, and the order effects run in
- [Haskell's `Debug.Trace`](https://hackage.haskell.org/package/base/docs/Debug-Trace.html)
  and [Rust's `dbg!`](https://doc.rust-lang.org/std/macro.dbg.html)
