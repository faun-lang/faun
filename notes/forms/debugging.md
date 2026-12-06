# Debugging

This note owns `dbg`: what it returns, when it writes, the `--debug` flag
that asks it to, and why it is the one place pure code writes anything.

## `dbg`

`dbg(value)` returns `value`. In a build asked for with `--debug`, it also
writes `value` on standard error, behind where the `dbg` is written and
what it was passed:

```ruby
square : Nat -> Nat
square(n) -> dbg(n) * n

main!(host) -> (
  host.println!(dbg(square(3)).to_str())
  host.exit!(0)
)
```

`faun run --debug square.fn` writes, on standard error:

```text
[square.fn:2] n = 3
[square.fn:5] square(3) = 9
```

and `9` on standard output, as `faun run square.fn` does alone.

What `dbg` is passed must have a `to_str`, as anything a string splices
does. That is checked with `--debug` or without, so a program that builds
one way builds the other:

```text
error: `Shape` has no method `to_str`
  --> shapes.fn:10:42
   |
10 | main!(host) -> host.exit!(U8.of_nat(area(dbg(Dot))))
   |                                          ^^^
   |
   = note: `dbg` needs `to_str`
   = help: derive it in the block of `Shape`: `to_str : Shape -> Str`
```

`dbg` is not an effect, so it stands anywhere a value does: inside an
argument, an operand, a guard, a lambda, a constant or an `expect`. Nothing
that calls it becomes an effect.

It may also stand on a line of its own, as an effect may and no other
value: `dbg(input)` alone on a line is there for what it writes, so it is
not rejected as a value thrown away, though without `--debug` it does
nothing.

To see one field, hand `dbg` the field: `dbg(state.cost)` returns the cost,
not `state`, so it goes where the cost is read.

## `--debug`

`faun run`, `faun test` and `faun build` take `--debug`, and it is all the
flag changes. Without it, each `dbg(value)` is `value` once its type is
checked, and the program is built as though it were written so. There is
no debug build and release build: the compiler optimizes the same way
either way, and `--symbols` names functions for a profiler apart from it.

`faun test --debug` writes what the expectations' `dbg`s write on standard
error, before saying which held.

## Best effort

What `dbg` writes is a help, and promises nothing. A program's meaning is
what it returns and what its effects do ([computation](../computation.md)),
and `dbg` is neither. A `dbg` writes, at most, each time what it is passed
is evaluated, and the compiler is free to work it out less often than the
source reads, or not at all:

- A `dbg` whose answer nothing needs may be left out with the work around
  it, as any unneeded pure work may.
- A `dbg` in a constant writes when the constant is evaluated. Today, a
  constant holding a `dbg` is evaluated where it is read, so it writes once
  for each place, though that may change.
- Two `dbg`s of one value written alike, or one in a call lifted out of a
  walk, may write once between them.
- Where the order two pure parts are evaluated in is the compiler's to
  choose, the order their `dbg`s write in is too.

Today a `dbg` writes more reliably than this: one is evaluated where its
line is, in the order lines are, as an effect's call is. That is how it is
built, not a promise. A program that leans on it, reading what it writes to
decide anything, has a bug.

## How it is built

`dbg` is no keyword but a name every module sees, as it sees what the
standard package exports. A local may bind the name again, and hides it
where it does; a module defining its own `dbg` is rejected. Resolution binds
it to one of two definitions in the target's host module, as `--debug`
asks:

```ruby ignore
dbg_shown : (Str, a) -> a where Printable(a)
dbg_shown(at, value) -> (
  fd_put!(Fd(2), "${at}${value}\n".to_utf8())
  value
)

dbg_hidden : (Str, a) -> a where Printable(a)
dbg_hidden(_, value) -> value
```

and hands each call where it is written as its first argument. Both ask
for `Printable`, which is what makes the type check alike either way.
`dbg_hidden` is inlined away, and what it was passed is all that is left.
`dbg_shown` calls the bodyless `fd_put!`, which keeps it in the order and
number it is called, as Barb keeps every call reaching a bodyless name. It
is the one definition without a `!` that the effect check lets call an
effect. Every target writes standard error the same way, so `dbg` works on
x86-64 Linux, under wasmtime and on the 6502.

## Open questions

- Whether `dbg` should be a keyword, so that a module defining its own
  `dbg` is told that the name is taken, where it is written, rather than,
  with no place, that its scope binds `dbg` twice.
- Whether a build without `--debug` should say how many `dbg`s it took out,
  and that `--debug` writes them. The compiler has no warnings
  ([lints](../lints.md)), so this would be its first.

## Rationale

### Why a `dbg` pure code may call?

Printing is how most debugging is done, and the place it is wanted is
usually deep in pure code: inside a walk, an argument or a constant. Every
alternative asks the program to change shape to look at it: hand the host
down, name each definition on the way with `!`, and lift each look out of
its argument onto a line of its own. That is a rewrite of the code being
looked at, done to look at it, and undone after. `dbg` is the one hole in
purity, kept small: it returns what it was passed, so nothing that reads
its answer can tell it is there.

### Why not an effect, written or inferred?

An effect is rejected inside an argument, on the right of `&` or `|`, in a
lambda and in a constant, which are the places `dbg` is most wanted. An
effect inferred behind the scenes, colouring every definition that reaches
a `dbg`, would make those refusals fire in code nobody touched, and would
stop the compiler treating the constants it reaches as constants. It would
also make `!` mean less: a definition without one could then write.

### Why a flag, and not a debug build?

A debug build buys other languages a fast compile, checks that panic, and
code a debugger can step through. Faun has none of those to buy: a compile
takes tens of milliseconds ([compile time](../compile-time.md)), there are
no panics ([anti-features](../anti-features.md)), and there is no debugger.
`dbg` is all a debug build would hold, so a flag for it is all there is.

### Why best effort, and not every `dbg` written as it reads?

A promise that each `dbg` writes once each time it is reached would make
`dbg` an effect to every pass: no constant holding one could be evaluated
while compiling, no call holding one lifted, no unneeded one left out. That
is a cost on the optimizer for something that should leave no mark on a
program's meaning. Haskell's `Debug.Trace` makes the same choice, and its
lesson is to say so plainly, since a print that does not appear costs a
programmer time only when it was expected to.

### Why stripped without `--debug`, and not refused in a build?

A `dbg` left in a program costs nothing without `--debug`, so a build
without it need not reject one. That a `dbg` should not be left in is a
lint's to say ([lints](../lints.md)).

## Related

- [Computation](../computation.md): purity, and the pure work that may be
  left out
- [Effects](effects.md): `!`, `Host`, and the order effects run in
- [Haskell's `Debug.Trace`](https://hackage.haskell.org/package/base/docs/Debug-Trace.html)
  and [Rust's `dbg!`](https://doc.rust-lang.org/std/macro.dbg.html)
