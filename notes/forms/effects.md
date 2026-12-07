# Effects and resources

This note owns how a Faun program touches the world: effects marked by `!`
in a name, `Host` as the authority every effect needs, the order effects run
in, the rule that an effect stands on a line of its own, and linear
resources such as `File`, which must be consumed exactly once. What each
host stream and error row holds is in the standard README; which host
modules to add next is brainstormed in [effects](../effects/README.md).

## Effects

An effect is a call of a name ending `!`. A definition that calls one is
named with `!` too; one without `!` is pure, and calling an effect from it,
or from a lambda passed to it, is rejected:

```text
error: `greet` cannot call the effect `println!`
 --> greet.fn:3:16
  |
3 | greet(host) -> host.println!("hi")
  |                ^^^^^^^^^^^^^^^^^^^
  |
  = note: `greet` is pure, since its name does not end in `!`
  = help: rename it to `greet!`, here and where it is called
```

Its signature says so too: an effect's type has `=>`, and a pure function's
`->`. The two must agree, so `greet! : Host -> {}` is rejected.

An effect stands at the top of a line: as a binding's value, as a body, as
what a line's `if` or `is` tests, or on a line of its own, where what
it returns is thrown away. It never stands inside an argument, an operand,
a guard or the right of `&`, nor on a line of a block in parentheses inside
one, so the order effects run in is the order of the lines, and no effect
is skipped by `&` or `|` leaving their right side unworked. A line `call!()?` passes a failure on. Only an effect may stand
alone on a line; any other value is bound to a name.

```ruby ignore
main! : Host => []
main!(host) -> (
  host.println!("Hello, world!")
  host.exit!(0)
)
```

## Host

`main!` is passed the program's one `Host`, and is `Host -> []` whether or
not it says so. The target's package says that in Faun, with a `start!` that
passes `main!` a `Host`. `Host`'s constructor is private to that package, whose
root is mounted at `std.host`, so no program can make one. Every effect is
a method of `Host` or of something reached from it: `host.stdout`,
`host.stdin`, `host.stderr` and `host.files`, each a value of its own type
that can be forwarded alone. `host.args` is read as a field is.

```ruby ignore
main!(host) -> (
  copied = copy!(host.files, host.stdout)
  host.exit!(status(copied))
)
```

(`crates/frontend/examples/files/copy.fn`.) `copy!` can open files and write
to standard output, and nothing else. A definition with no clauses, whose
answer the target supplies, may be written only in the target's own
package.

Effects run in the order written. Barb, the core every program is lowered
to, keeps the order and number of calls to any bodyless definition whose name
ends in `!`, and the path each is made on; there is no world value threaded beside them. Pure work
may move across an effect, or be left out where nothing reads it.

`exit! : (Host, U8) => []` ends the program with a status. `[]`, the empty
tag row, has no values, so `exit!` never returns, and `main!` returning
`[]` ends every path in a call that never returns: `exit!`, or one of the
runners, `run!` and `run_stdin!`, which hand a pure function its input,
print its answer and finish.

## Resources

A `File` is a resource: whatever opens one must use it up exactly once on
every way it continues, by closing it or by returning it to something that
does. Dropping one, using one after it is closed, and leaving by `?` while
one is held are each rejected.

`?` closes nothing, so a file is closed before `?` is asked of what reading
it returned:

```ruby ignore
measure! : Files => Result(Nat, IoError)
measure!(files) -> (
  source = files.open!("input.txt", Read)?
  counted = size!(source)
  closing = source.close!()
  n = counted?
  closed = closing?
  Ok(n)
)
```

Nothing is written to say what a function does with a file it is passed.
One that only reads it, writes it, or hands it on to what does the same
lends it, and may leave by `?`, since its caller still holds the file:

```ruby ignore
size! : File => Result(Nat, IoError)
size!(file) -> (
  bytes = file.read_to_end!()?
  Ok(bytes.len())
)
```

One that closes or returns it on every way it continues takes it. One that
does one on some ways and the other on others is rejected. A type holding a
file, such as `List(File)` or `Result(File, OpenError)`, is a resource too.
A test or arm that names the file in its pattern takes the value apart; the
standard README's resource paragraphs say how records and failed tests
hold one.

What makes `File` a resource is the target's declaration that closing a
descriptor consumes what it is passed. `Host`, `Stdout` and `Files` have no
such routine and may be copied and passed freely.

## Open questions

The README leaves two questions open:

- **FFI.** How a program reaches a C library. The archived
  [host interface draft](../archive/rfcs/drafts/host-interface.md) and
  [bindings](../effects/bindings.md) sketch wrapping one behind a
  Faun-native host module, with no pointers in the language.
- **Concurrency.** [Concurrency](../concurrency.md) proposes pure work on
  other cores, then workers that share nothing. Waiting for many things in one is the
  [poller](../effects/events.md)'s.

## Rationale

### Why `!` in the name?

So a reader sees every effect where it is called, and the compiler can
check purity from a name alone. A pure definition is then one whose calls
may be shared, reordered or left out, and the optimizer relies on that.
Since effects stand one to a line, evaluation order inside an expression
is never observable.

The mark is one bit: a signature says that a definition may do something,
not what. The capabilities it is passed say what it can reach, and that is
the finer record. Writing a set of effects into every type would change
every caller's signature when a callee gains one.

### Why `=>` as well as `!`?

A callback's type has no name to put a `!` in, and neither has a lambda.
While only names were marked, `each!` and `map` took the same type,
`a -> b`, and a signature did not say that one runs effects and the other
cannot. `each! : (List(a), a => b) => {}` says it, and a callback can be
handed an effect, since its type says whether it takes one.

On a definition the arrow repeats the `!`. Writing `->` there would make the
arrow mean one thing on a definition and another on a callback, and dropping
the `!` would hide effects where they are called. So both are written, and
the compiler checks that they agree.

A lambda is marked by neither: the type of the parameter it is passed for
says what it may do. A pure function goes where `=>` is asked for, and an
effect never where `->` is.

### Why capabilities, and no ambient authority?

A program can touch only what it was passed. There is no global stdout or
file system to name, and importing a module grants nothing, so a library
passed `Stdout` cannot open a file. Authority is not a feature of its own:
it is a value of a type whose constructor is private, and narrowing it is
passing a field. A target supplies only what a program reaches, so a
program that never reads `host.args` makes its target produce nothing.

The cost is that an effectful helper deep in a program needs its
capability passed down every call on the way. Pass the narrowest one, as
`copy!` takes `Files` and `Stdout` rather than `Host`.

### Why no effect handlers, IO monad, effect polymorphism or `async`?

Each needs functions as values, and Faun's are second class: a callback is
passed straight into a call and never held.

- **Handlers** capture the rest of a computation as a continuation, a
  suspended function value that Faun has no way to hold, and would have to
  say how a linear file inside one is copied.
- **An IO monad** sequences effects where the compiler cannot. Faun's
  compiler already keeps their order, and a monad needs higher-kinded types
  and suspended computations, neither of which Faun has.
- **Effect polymorphism** ranges over an unknown effectful callee, and
  there is none: every effectful call names its callee.
- **`async`** would split every function in two. How Faun does concurrency
  is open.

What Faun does allow is narrower than effect polymorphism: an **effectful
callback**. An effect may take a parameter whose type has `=>`, named with a
`!`, as `each!(list, visit!)` takes `visit!`, and calls it as it calls any effect,
on a line of its own, in order. An effect hands one on: a named effect,
`each!(words, shout!)`, a callback it was itself passed, or a lambda that
uses an effect, `each!(words, |word| out.println!(word))`. A pure function
may be passed there too. A pure definition takes no such parameter and
forwards no effect, and an effect goes only where the parameter's type has
`=>`, which is checked once every call names its callee: `map(words, shout!)`
is refused, since `map` is free to call its function once, twice or not at
all. A callback may be passed an effect in turn where its own type takes one,
as `(Str, Str => {}) => {}` does, and then no function that takes only a pure
one is passed for it. After specialization a callback is a direct call of the
effect it was, so the rest of the reasoning above holds as written:
every effectful call names its callee, and loans are read from bodies.

A lambda reads the capabilities and files around it, so `each!` hands
`visit!` nothing but the element. It borrows a file it captures and never
closes or returns it, since whatever calls the lambda may call it any
number of times. `with_file!(name, files, use!)` can be written; there is
still no effectful `map`, since a pure walk stays pure.

### Why linear resources instead of destructors or RAII?

Closing is an effect: it is observable and can fail. `close!` returns
`Result({}, CloseError)`, and that row holds `NoSpace`: a write the target
accepted can still be found not to fit when the file is closed. A
destructor run at the end of a scope would be a hidden call with nowhere to
put its error. Many resources also have more than one way to finish:
flush or discard, wait or kill, commit or roll back. Choosing one is the
program's policy, not the compiler's.

Memory is different: releasing a value runs no program code, cannot fail,
and chooses nothing, so the compiler frees memory implicitly
([memory](../machine/memory.md)) and never closes a file. The cost is one
explicit close on every way a function continues, which the checker points
to where it is missing.

### Why are loans inferred, with no borrow syntax?

Every effectful call names its callee, effectful functions are never
values, and the only way to keep a file past a call is to answer it, which
is taking it. So the compiler
knows, at every call, whether the callee lends or takes each file, by
reading its body, and nothing a borrow syntax would say is unknown. A loan
lasts for its call: there are no references and no lifetimes.

Ori first threaded the handle through every call, `read!` returning the
file back beside its result, which stranded the file wherever `?` left and
filled helpers with `file2` and `file3`. The cost of inference is that
whether a function lends or takes is part of its interface without being
written in its signature.

### Why does `?` close nothing?

`?` passes an `Err` on, in pure code and effectful alike. If it closed
what was held, a visible early return would hide effects, and their errors
would have nowhere to go, nor would it be clear which close to make or
which error wins. Instead, leaving by `?` while a file is held is rejected,
and the message says to close first and ask `?` after, as `measure!` does.
A helper that only lends a file uses `?` freely.

### Why is exit `exit!`?

Ending a program is observable: the status is what a shell or a test
harness reads. So it is an effect, needs `Host`, and stands where effects
do. Its answer, `[]`, says that nothing follows it, and an entry returning
`[]` makes every way out of `main!` an effect rather than an implicit
return status. The status is a `U8` because a byte is all every target
keeps: Linux reports only the low eight bits, so a status evaluated from a
`Nat` says how it is cut down, `U8.of_nat(n)`.

### Why not refuse an effect's answer dropped on a line of its own?

An effect alone on a line throws away what it returns, so
`host.stdin.read_to_end!()` there drops a `Result`, and a failed read goes
by unseen. Rejecting that, and asking for `_ = call!(…)` wherever a result
other than `{}` or `[]` is dropped, was weighed and rejected: it would cost
every program that prints, where it would catch little.

- **Printing returns a `Result`,** since a write can fail, so every print on
  a line of its own would need `_ =`, hello world first. `main!` returns
  `[]` and cannot pass the failure on with `?`. A marker on every print
  stops marking anything: a `_ =` before a write to a file that matters
  would look like all the others.
- **A debugging print** would need `_ =`, or a `?` its function's error
  type may not hold.
- **A print added to a function with a closed error row** and passed on
  with `?` puts `WriteError` in that row and in every caller's above it, as
  a checked exception does.

Making printing answer `{}`, the host ending the program on a failed write
as Python does on a broken pipe, would keep every print as written, but
printing would be the one effect whose failure no program can see, and a
program writing a report it must not lose could not tell it was lost.

A dropped `Result` gets a [warning](../lints.md) instead, except from
printing, for the reasons above.

The cost is that a failed print stays silent where nothing looks at it.

## History

- **2026-10-04:** rejecting an effect's dropped answer was proposed and
  rejected the same day. Settling whether `&` on `Bool` should
  short-circuit led to writing down that effects stand one to a line, which
  was already enforced in all but this one form. A sketch carrying a
  `discarded` flag from the syntax tree into the checker rejected about forty
  tests, nearly all through the one printing line in the runner `faun test`
  generates for expectations, beside eleven printing lines in the corpus.
  The same day a line `call!()?` was allowed to stand on its own.
- **2026-11-10:** loops were removed ([iteration](../iteration.md)), so an
  effect is no longer tested by one, and an effectful walk is a recursive
  `!` definition.
- **2026-11-21:** a block in parentheses inside an expression stopped
  letting its lines stand alone. An effect on one ran where the
  expression worked the block out: inside an argument out of line order,
  and on the right of `&` or `|` on `Bool` not at all where the left
  decided.
- **2026-12-06:** with warnings built, a dropped `Result` came to get one,
  except from printing.
- **2026-12-07:** a lambda passed for a parameter named with a `!` came to
  call effects, and `List.each!` lost the `context` it had carried for want
  of that. The same day `=>` came to mark an effect's type, a callback's
  included. Until then an effect could be passed on to a callback that was a
  pure function, which called it.

## Related

- [Pattern matching](pattern-matching.md): tests and arms that destructure a
  value holding a file
- [Memory](../machine/memory.md): reference counting, which frees memory
  implicitly where resources must be closed explicitly
- [Architecture](../machine/architecture.md): bodyless calls, and how Barb
  keeps their order
- [Values and functions](../values/functions.md): second-class callbacks,
  which rule out effectful ones
- [Host effects brainstorm](../effects/README.md) and
  [roadmap](../effects/roadmap.md): host modules to come
- [Lints](../lints.md): lines whose dropped answer is a `Result`
