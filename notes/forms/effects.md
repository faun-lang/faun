# Effects and resources

This note owns how a Faun program touches the world: effects marked by `!`
in a name, `Host` as the authority every effect needs, the order effects run
in, the rule that an effect stands on a line of its own, and linear
resources such as `File`, which must be consumed exactly once. The host's
streams and error rows are in the standard README. Host modules to add next
are in [effects](../effects/README.md).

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
what a line's `if` or `is` tests, or on a line of its own, where its result
is discarded. It never stands inside an argument, an operand, a guard or
the right of `&`, nor on a line of a block inside one. So effects run in
the order of the lines, and `&` or `|` never skips one. A line `call!()?`
passes a failure on. Only an effect may stand alone on a line.

```ruby ignore
main! : Host => []
main!(host) -> (
  host.println!("Hello, world!")
  host.exit!(0)
)
```

## Host

`main!` is passed the program's one `Host`, and is `Host => []` whether or
not it says so. `Host`'s constructor is private to the target's package,
which is imported as `std.host`, so no program can build one. Every effect
is a method of `Host` or of something reached from it: `host.stdout`,
`host.stdin`, `host.stderr` and `host.files`, each a value of its own type
that can be passed alone. `host.args` is read as a field is.

```ruby ignore
main!(host) -> (
  copied = copy!(host.files, host.stdout)
  host.exit!(status(copied))
)
```

`copy!` can open files and write to standard output, and nothing else. A
definition with no clauses, which the target implements, may be written
only in the target's own package.

Effects run in the order written, and each runs as many times as written.
Pure work may move across an effect, or be omitted where nothing reads it.

`exit! : (Host, U8) => []` ends the program with a status. `[]`, the empty
tag row, has no values, so `exit!` never returns. Since `main!` returns
`[]`, every path through it ends in a call that never returns: `exit!`, or
one of the runners, `run!` and `run_stdin!`.

### Effectful callbacks

An effect may take a parameter whose type has `=>`, named with a `!`, as
`each!(list, visit!)` does. It calls the parameter as it calls any effect,
on a line of its own. The argument is a named effect, a callback the caller
was itself passed, a lambda that uses an effect, `each!(words, |word|
out.println!(word))`, or a pure function. A pure definition takes no such
parameter, so `map(words, shout!)` is rejected: `map` is free to call its
function once, twice or not at all.

A lambda reads the capabilities and files around it. It borrows a file it
captures and never closes or returns it, since its caller may call it any
number of times.

## Resources

A `File` is a resource: whatever opens one must consume it exactly once on
every path, by closing it or by returning it. Dropping one, using one after
it is closed, and returning by `?` while one is open are each rejected.

`?` closes nothing, so a file is closed before `?` is applied to what
reading it returned:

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

No syntax says what a function does with a file it is passed. A function
that only reads it, writes it, or passes it to another that does the same
borrows it. It may return by `?`, since its caller still owns the file:

```ruby ignore
size! : File => Result(Nat, IoError)
size!(file) -> (
  bytes = file.read_to_end!()?
  Ok(bytes.len())
)
```

A function that closes or returns the file on every path takes it. One
that borrows on some paths and takes on others is rejected. A type that
contains a file, such as `List(File)` or `Result(File, OpenError)`, is a
resource too. The standard README says how records and failed tests treat
one.

`File` is a resource because the target declares that closing a descriptor
consumes its argument. `Host`, `Stdout` and `Files` have no such routine
and may be copied and passed freely.

## Open questions

- **FFI.** How a program reaches a C library.
  [Bindings](../effects/README.md#bindings-to-c-libraries) sketches wrapping one behind a
  Faun-native host module, with no pointers in the language.
- **Concurrency.** [Concurrency](../concurrency.md) proposes pure work on
  other cores, then workers that share nothing. Waiting for many things at
  once is the [poller](../effects/README.md#events)'s.

## Rationale

### Why `!` in the name?

So a reader sees every effect where it is called, and the compiler can
check purity from a name alone. A pure definition is one whose calls may be
shared, reordered or omitted, and the optimizer relies on that. Since
effects stand one to a line, evaluation order inside an expression is never
observable.

The mark is one bit: a signature says that a definition may do something,
not what. The capabilities it is passed say what it can reach. A set of
effects in every type would change every caller's signature when a callee
gains one.

### Why `=>` as well as `!`?

A callback's type has no name to put a `!` in, and neither has a lambda.
With only names marked, `each!` and `map` took the same type, `a -> b`, and
a signature did not say that one runs effects and the other cannot. `each!
: (List(a), a => b) => {}` says it.

On a definition the arrow repeats the `!`. Writing `->` there would make the
arrow mean one thing on a definition and another on a callback, and dropping
the `!` would hide effects where they are called. So both are written, and
the compiler checks that they agree.

A lambda is marked by neither: the type of the parameter it is passed for
says what it may do.

### Why capabilities, and no ambient authority?

A program can touch only what it was passed. There is no global stdout or
file system to name, and importing a module grants nothing, so a library
passed `Stdout` cannot open a file. Authority is not a feature of its own:
it is a value of a type whose constructor is private, and narrowing it is
passing a field.

The cost is that an effectful helper deep in a program needs its
capability passed down every call on the way. Pass the narrowest one, as
`copy!` takes `Files` and `Stdout` rather than `Host`.

### Why no effect handlers, IO monad, effect polymorphism or `async`?

Each needs functions as values, and Faun's are second class: a callback is
passed directly into a call and never stored.

- **Handlers** capture the rest of a computation as a continuation, a
  suspended function value that Faun cannot store, and would have to say
  how a linear file inside one is copied.
- **An IO monad** sequences effects where the compiler cannot. Faun's
  compiler already keeps their order, and a monad needs higher-kinded types
  and suspended computations, neither of which Faun has.
- **Effect polymorphism** ranges over an unknown effectful callee, and
  there is none: every effectful call names its callee.
- **`async`** would split every function in two. How Faun does concurrency
  is open.

An [effectful callback](#effectful-callbacks) is narrower than effect
polymorphism. After specialization a callback is a direct call of the
effect it was passed, so every effectful call still names its callee.
There is no effectful `map`, since a pure walk stays pure.

### Why linear resources instead of destructors or RAII?

Closing is an effect: it is observable and can fail. `close!` returns
`Result({}, CloseError)`, and that row contains `NoSpace`: a write the target
accepted can still be found not to fit when the file is closed. A
destructor run at the end of a scope would be a hidden call with nowhere to
put its error. Many resources also have more than one way to finish:
flush or discard, wait or kill, commit or roll back. Choosing one is the
program's policy, not the compiler's.

Memory is different: releasing a value runs no program code, cannot fail,
and chooses nothing, so the compiler frees memory implicitly
([memory](../machine/memory.md)) and never closes a file. The cost is one
explicit close on every path through a function. The checker reports
where one is missing.

### Why are loans inferred, with no borrow syntax?

Every effectful call names its callee, effectful functions are never
values, and the only way to keep a file after a call is to return it, which
is taking it. So the compiler knows, at every call, whether the callee
borrows or takes each file, by reading its body. A borrow syntax would say
nothing new. A loan lasts for its call: there are no references and no
lifetimes.

Ori first threaded the handle through every call, with `read!` returning
the file beside its result. That stranded the file wherever `?` returned,
and filled helpers with `file2` and `file3`. The cost of inference is that
whether a function borrows or takes is part of its interface and is not
written in its signature.

### Why does `?` close nothing?

`?` passes an `Err` on, in pure code and effectful alike. If it closed open
files, a visible early return would hide effects, and their errors would
have nowhere to go. It would also be unclear which way to close and which
error wins. So returning by `?` while a file is open is rejected, and the
error says to close first and apply `?` after, as `measure!` does. A helper
that only borrows a file uses `?` freely.

### Why is exit `exit!`?

Ending a program is observable: the status is what a shell or a test
harness reads. So it is an effect, needs `Host`, and stands where effects
do. Its type, `[]`, says that nothing follows it, and an entry that returns
`[]` makes every exit from `main!` an effect and not an implicit status.
The status is a `U8` because a byte is all that every target keeps: Linux
reports only the low eight bits. A status computed from a `Nat` says how it
is reduced, `U8.of_nat(n)`.

### Why not refuse an effect's answer dropped on a line of its own?

An effect alone on a line discards its result, so
`host.stdin.read_to_end!()` there drops a `Result`, and a failed read is
not seen. Requiring `_ = call!(…)` wherever a result other than `{}` or
`[]` is dropped was tried on 2026-10-04 and rejected: it would cost every
program that prints, and catch little.

- **Printing returns a `Result`,** since a write can fail, so every print on
  a line of its own would need `_ =`, hello world first. `main!` returns
  `[]` and cannot pass the failure on with `?`. A marker on every print
  stops marking anything: a `_ =` before a write to a file that matters
  would look like all the others.
- **A debugging print** would need `_ =`, or a `?` its function's error
  type may not contain.
- **A print added to a function with a closed error row** and passed on
  with `?` puts `WriteError` in that row and in every caller's above it, as
  a checked exception does.

Printing could return `{}`, with the host ending the program on a failed
write as Python does on a broken pipe. Printing would then be the one
effect whose failure no program can see, and a program that writes a report
it must not lose could not know that it was lost.

A dropped `Result` gets a [warning](../lints.md) instead, except from
printing, for the reasons above.

The cost is that a failed print is silent where nothing checks it.

## History

- **2026-11-21:** a block inside an expression stopped letting its lines
  stand alone, where an effect on one had run out of line order or been
  skipped by `&` and `|`.
- **2026-12-06:** a dropped `Result` came to get a warning, except from
  printing.
- **2026-12-07:** `=>` came to mark an effect's type, and a lambda passed
  for a `!` parameter came to call effects. Before, an effect could be
  passed to a callback that was a pure function.

## Related

- [Pattern matching](pattern-matching.md): tests and arms that destructure a
  value containing a file
- [Memory](../machine/memory.md): reference counting, which frees memory
  implicitly where resources must be closed explicitly
- [Architecture](../machine/architecture.md): bodyless calls, and how Barb
  keeps their order
- [Values and functions](../values/functions.md): second-class callbacks
- [Host effects brainstorm](../effects/README.md) and
  [roadmap](../effects/README.md#order-of-work): host modules to come
- [Lints](../lints.md): lines whose dropped result is a `Result`
