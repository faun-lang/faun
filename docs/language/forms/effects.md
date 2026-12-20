# Effects and resources

This note owns how a Faun program touches the world: effects marked by `!`
in a name, `Host` and the capabilities every effect needs, the order effects run
in, where an effect may stand, and linear
resources such as `File`, which must be consumed exactly once. The host's streams and error rows are in each
target's host module, under `std/targets/`. Host modules to
add next are in [effects](../effects/README.md).

## Effects

- **An effect is a call of a name ending `!`.** A definition that calls one
  is named with `!` too. One without `!` is pure, and calling an effect from
  it, or from a lambda passed to it, is rejected.
- **An effect's type has `=>`,** and a pure function's `->`. The name and
  the arrow must agree, so `greet! : Host -> {}` is rejected.
- **A step marked `!` or `?` may stand anywhere in an expression except
  where it might be skipped: the right-hand side of `&` or `|`, or a
  guard.** An effect's call and a `?` are steps, and follow this one rule.
  So an effect may be an argument, `write!(out, read!())`, a receiver,
  `host.args!().len()`, an operand, a member of a tuple, list or record, a
  `${…}` splice or a lambda's body, and is rejected on the right of `&` or
  `|`, in a clause's or an arm's guard, and on a line of a block in one of
  those. A lambda's steps are its own, taken where it is called.
- **Steps run left to right, inner before outer,** each as many times as
  written: a call's arguments in order, then the call, and a receiver
  before its method. `f(a!(), b!())` runs `a!` and then `b!`, as `f(p(x)?,
  q(x)?)` returns the error of `p` where both fail, and in `f(a!(), b?)`
  `a!` has run before `b?` returns. Lines run in order, and `&` or `|`
  never skips a step. Pure work may move across an effect, or be omitted
  where nothing reads it.
- **Only an effect may stand alone on a line.** A line `call!()?` passes a
  failure on.
- **Whatever comes from outside the program comes through an effect.** A
  pure value is computed from the program alone. Every routine a target
  declares is an effect, so whatever the system hands over, such as the
  command line, the clock or random bytes, is read with a `!` call.

## Host

- **`main!` is passed the program's `Host`,** and is `Host => []`
  whether or not it says so. A program leaves the signature out, and
  imports `Host` only to pass it on.
- **What a program is handed is a field, and what it does is a `!`
  method.** `Host` is a record. Its fields are the capabilities it is
  handed, `host.stdin`, `host.stdout`, `host.stderr` and `host.files`, each
  a value of its own type that can be passed alone. Reading and writing are
  methods of each capability, `host.stdin.read_to_end!()`, and an action on
  the whole program is a method of `Host`: `host.args!()` reads the
  arguments, and `host.exit!(0)` ends the program. A `copy!(host.files,
  host.stdout)` can open files and write to standard output, and nothing
  else.
- **No program can create a capability.** The constructor of each
  capability type, such as `Stdout` or `Files`, is private to the target's
  package, which is imported as `std.host`. `Host` itself is open: a
  program may build one from capabilities it already holds, and gains
  nothing by it.
- **A definition with no clauses,** which the target implements, may be
  written only in the target's own package.
- **`exit! : (Host, U8) => []` ends the program with a status.** `[]`, the
  empty tag row, has no values, so `exit!` never returns. Since `main!`
  returns `[]`, every path through it ends in a call that never returns:
  `exit!`, or one of the runners, `run!` and `run_stdin!`.

### Effectful callbacks

An effect may take a parameter whose type has `=>`, named with a `!`, as
`each!(list, visit!)` does. It calls the parameter as it calls any effect.
The argument is a named effect, a callback the caller
was itself passed, a lambda that uses an effect, `each!(words, |word|
out.println!(word))`, or a pure function. A pure definition takes no such
parameter, so `map(words, shout!)` is rejected: `map` is free to call its
function once, twice or not at all.

A lambda reads the capabilities and files around it. It borrows a file it
captures and never closes or returns it, since its caller may call it any
number of times.

## Resources

A `File` is a resource: whatever opens one must consume it exactly once on
every path, by closing it or by returning it.

- **Rejected:** dropping a file, using one after it is closed, and
  returning by `?` while one is open.
- **`?` closes nothing.** A file is closed before `?` is applied to what
  reading it returned: `counted = size!(source)`, then `closing =
  source.close!()`, then `counted?` and `closing?`.
- **No syntax says what a function does with a file it is passed.** A
  function that only reads it, writes it, or passes it to another that does
  the same borrows it. It may return by `?`, since its caller still owns the
  file. A function that closes or returns the file on every path takes it.
  One that borrows on some paths and takes on others is rejected.
- **A type that contains a file,** such as `List(File)` or `Result(File,
  OpenError)`, is a resource too.
- **`File` is a resource because the target declares that closing a
  descriptor consumes its argument.** `Host`, `Stdout` and `Files` have no
  such routine and may be copied and passed freely.

## Open questions

- **FFI.** How a program reaches a C library. Nothing is built.
  [Bindings](../effects/README.md#bindings-to-c-libraries) sketches the
  direction: a binding is trusted code in a target, generated from a small
  annotation beside a C header, and Faun source sees no C declaration,
  pointer or calling convention.
- **Concurrency.** Nothing is built. The direction is that only a value,
  or a resource passed whole, crosses between pieces running at once, so
  there is no shared variable and no lock. Pure work on other cores would
  come first, as a parallel map or a task whose result is an event, then
  workers: loops on threads with heaps of their own, each taking one
  message at a time from a bounded inbox. A thread or an interrupt step is
  a second place to enter a program, which Barb would have to allow.
  Waiting for many things at once is the
  [poller](../effects/README.md#events)'s.

## Rationale

### Why `!` in the name?

So a reader sees every effect where it is called, and the compiler can
check purity from a name alone. A pure definition is one whose calls may be
shared, reordered or omitted, and the optimizer relies on that. An
effect's place among other steps is not free: steps run left to right,
inner before outer, so the order effects happen in is the order they are
written in, within a line as across lines.

The mark is one bit: a signature says that a definition may do something,
not what. The capabilities it is passed say what it can reach. A set of
effects in every type would change every caller's signature when a callee
gains one.

### Why may an effect stand inside an expression?

So a program reads what it needs where it uses it, `host.args!().len()`
or `write!(out, read!())`, rather than naming each result on a line above
for one use. Order is what a line of its own bought, and the order inside
an expression is already defined, left to right and inner before outer,
for `?`: an effect follows it. One rule for both marks means one rule to
learn, and one place in the parser that keeps it.

The places still rejected are those where a step might not run. The right
of `&` or `|` on `Bool` runs only where the left does not decide, and a
guard only where the patterns before it match and earlier guards fail. A
skipped effect is silent, and a skipped `?` hides a failure, so a reader
who sees one there cannot tell from the line whether it ran. A branch of an
`if` or an arm also may not run, but says so: choosing is what it is for.

The cost is that a line can do several things, and two effects on it, such
as `pair(read!(), read!())`, rely on the order of their arguments.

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
passing a field, `host.stdout`.

The cost is that an effectful helper deep in a program needs its
capability passed down every call on the way. Pass the narrowest one, as
`copy!` takes `Files` and `Stdout` rather than `Host`.

### Why are capabilities fields, and effects methods?

So the spelling says which is which. Reading a field does nothing:
`host.stdout` is a value the program was handed, and reading it twice
reads the same value. A `!` method does something, and only a `!` method
does. When capabilities were methods, `host.stdout()` looked like a call
that might do something, and a program could not tell a selector from an
effect without its signature.

`Host` needs no seal for this. Authority is in the capability types, whose
constructors only the target's package can call, so a `Host` built by a
program contains only what it already held. Opening `Host` lets a program
take a host apart with a pattern or an update. The cost is that the fields are the host's interface: a target
that renames one breaks the programs that read it, as renaming a method
would.

The arguments are not a field, because they come from the system: a field
holds only a capability. `host.args!()` reads them each time it is called,
and builds their list then, so a program that never calls it pays nothing,
and one that calls it in a loop pays each time round. A program counts its
arguments with `host.args!().len()`.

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
([memory](../../compiler/memory.md)) and never closes a file. The cost is one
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
error says to close first and apply `?` after. A helper
that only borrows a file uses `?` freely.

### Why is exit `exit!`?

Ending a program is observable: the status is what a shell or a test
harness reads. So it is an effect, needs `Host`, and stands where effects
do. Its type, `[]`, says that nothing follows it, and an entry that returns
`[]` makes every exit from `main!` an effect and not an implicit status.
The status is a `U8` because a byte is all that every target keeps: Linux
reports only the low eight bits. A status computed from a `Nat` says how it
is reduced, `U8.wrap(n)`.

### Why does a failed print end the program?

`print!`, `println!` and `print_lines!` return `{}`. A print that cannot be
written ends the program at once with status 1, and writes nothing about
it.

- **A print that returned a `Result` would cost every program,** hello
  world first. `main!` returns `[]` and cannot pass the failure on with
  `?`. A debugging print would need `_ =`, or a `?` that puts `WriteError`
  in its function's error row and in every caller's above it, as a checked
  exception does.
- **Status 1 is what the runners finish with** when their output cannot be
  written, so a failed standard output has one behaviour.
- **A reader that leaves on purpose,** as `| head` does, is not answered
  with a message on standard error.
- **Printing is a method of `Host`, beside `exit!`,** since it may end the
  whole program, while reading is a method of `Stdin`.

The failure is still seen, by whoever runs the program, through its
status. A program that must see it itself, to stop a loop cleanly on
`Err(BrokenPipe)` or to finish with a status of its own, writes with
`host.stdout.write_all!`, which returns the `Result`. Every write to a
stream, a file or a socket returns one.

The cost is control that leaves from inside a print, though only from
these three, whose type says they return nothing, and on every target
alike, through `exit!`. A file left open is not closed, so its close error
is lost. Status 1 can also collide with a program's own meaning for it,
such as "no match".

### Why not reject an effect's result dropped on a line of its own?

An effect alone on a line discards its result, so
`host.stdin.read_to_end!()` there drops a `Result`, and a failed read is
not seen. Since printing returns `{}`, every `Result` dropped this way is a
real read, write or close.

It gets a [warning](../../compiler/lints.md), not an error. A warning is a
fact that is fine for the next five minutes, and a `Result` dropped while
debugging is one. `--deny-warnings` fails a build of finished code on it.
`_ = call!(…)` says that dropping it was meant.

The only exemption is `dbg`, which returns its argument and may stand on a
line of its own.

## History

- **2026-11-21:** a block inside an expression stopped letting its lines
  stand alone, where an effect on one had run out of line order or been
  skipped by `&` and `|`.
- **2026-12-06:** a dropped `Result` came to get a warning, except from
  printing.
- **2026-12-07:** `=>` came to mark an effect's type, and a lambda passed
  for a `!` parameter came to call effects. Before, an effect could be
  passed to a callback that was a pure function.
- **2026-12-17:** `Host` became an open record whose capabilities and
  arguments are fields, `host.stdout` and `host.args`. Before, it was a
  sealed token, and each was a method, `host.stdout()`.
- **2026-12-17:** reading the command line became an effect,
  `host.args!()`, and the `args` and `argument_count` fields went. Before,
  `start!` built the arguments into a field and the routines that read them
  passed for pure.
- **2026-12-18:** an effect came to stand anywhere in an expression but
  where it might be skipped, by the rule `?` followed: an argument, a
  receiver, an operand, a member, a splice or a lambda's body. Before, it
  stood at the top of a line, as a binding's value, a body, or what a
  line's `if` or `is` tested. A `?` came to be rejected in an arm's guard,
  as it already was in a clause's, so the two marks are rejected in the
  same places. A record update came to evaluate its replacements before
  the record, in the order written, where a `?` in the record had returned
  before one in a replacement.
- **2026-12-19:** `print!`, `println!` and `print_lines!` came to return
  `{}`, ending the program with status 1 when their output cannot be
  written. Before, they returned a `Result`, which a dropped-`Result`
  warning let pass, as it let pass any method named like one of them.

## Related

- [Pattern matching](pattern-matching.md): tests and arms that destructure a
  value containing a file
- [Memory](../../compiler/memory.md): reference counting, which frees memory
  implicitly where resources must be closed explicitly
- [Architecture](../../compiler/architecture.md): bodyless calls, and how Barb
  keeps their order
- [Values and functions](../values/functions.md): second-class callbacks
- [Host API design](../effects/README.md): why each host contract has
  its shape, and the order of work
- [Lints](../../compiler/lints.md): lines whose dropped result is a `Result`
