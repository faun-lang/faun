# Computation

Faun evaluates expressions eagerly and runs effects in source order.
The compiler may omit unused pure computations. It evaluates a constant
at most once per run and implements iteration with tail calls.

## Strict evaluation

Faun evaluates arguments before a call and evaluates block bindings in
source order. A conditional evaluates only the selected branch, a match
only the selected arm, and a definition only the selected clause.

`Bool.select` is an ordinary definition, so both of its candidates are
evaluated before it is called. `if` is the form that chooses:

```ruby
halve(n) -> if n == 0 then 0 else n / 2

expect True.select(1, 2) == 1
expect halve(10) == 5
```

Effects happen in the order their lines are written. An effect is written
on a line of its own, or is bound to a name there. One inside an argument
is rejected. So the lines of a body are the order of its effects:

```ruby
main!(host) -> (
  host.println!("one")
  host.println!("two")
  host.exit!(0)
)
```

## Purity

A definition whose name does not end in `!` is pure: it computes a result
from its arguments and does nothing else. It cannot call an effect. Effects
come only from the `Host` a program is passed
([effects](forms/effects.md)). Under `--debug`, `dbg` may write to standard
error from pure code, and what it writes is not part of what a program
means ([debugging](forms/debugging.md)).

Nothing changes in place. `=` binds a name again and shadows the earlier
binding to the end of its block. It never changes a value, so `snapshot =
order` keeps its value when `order` is bound again, and a definition with
steps is as pure as one without.

## Unneeded work may be left out

A value is needed where the program's behaviour depends on it: it is passed
to a host call, it is the program's result, or a match deciding either of
those destructures it. A pure computation whose result is unused may be
left out. Here `spin` never returns, and nothing reads `ignored`:

```ruby
spin : Nat -> Nat
spin(n) -> spin(n + 1)

main!(host) -> (
  ignored = spin(0)
  host.println!("finished")
  host.exit!(0)
)
```

The program may print `finished`, or may hang before it. A program must not
rely on either. Host calls are never left out, reordered or repeated.

The compiler omits work only where it can prove the result is unused. A
list read only for its first element is built only that far:
`models(formula).first()`, over a search that returns every model, stops at
the first. The same applies to `is_empty`, and to `find`, `any` and `all`,
which stop at what they accept.

## A constant is worked out once

A definition with no parameters is a constant, and its body is evaluated at
most once in a run, however often and wherever it is named. A table may be
named inside the walk that reads it:

```ruby
squares : List(Nat)
squares = List.range(1000).map(|n| n * n)

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> total(rest, sum + squares.get(n).ok_or(0))

expect total([1, 2, 3], 0) == 14
```

A constant the compiler can evaluate is a literal in the image. Any other
is evaluated where it is read, if that place runs at most once, or by the
program's entry before the code that reads it
([Barb](machine/barb.md)).

A call whose arguments are all written at the call, and which reads nothing
from its enclosing definition, is a constant too. `Regex.compile("err.*")`
beside the match that uses it, in a definition called for every line, is
compiled once. So is the pattern in `find("err.*", line)`, where `find`
compiles what it is passed. Only a closed call that returns a structure,
such as a map, a record or a tagged value, is lifted this way.

A constant is pure, so a program can observe only the time it takes, and
whether a run that never needs it hangs on it. A constant that only some
paths read may be evaluated on a path that does not read it, and one that
never returns then hangs the program.

## Termination is not checked

A pure call either returns or never returns. A needed call that never
returns hangs the program there, after every host effect written before it
and before any written after it. Recursion that exhausts the stack is the
target running out of memory, outside what a program means. On x86-64 Linux
and on the 6502 the program writes `stack overflow` to standard error and
exits with status 3. Under wasmtime the engine stops it with a trap.

No program is rejected for not terminating. The reasons, the measurements
and the cost are in [totality](totality.md).

## Iteration is tail calls

Faun has no loops: a walk is a function calling itself, a fold, or a
library function ([iteration](iteration.md)).
A call whose result is its caller's result is a jump on every target, so a
step costs a jump and millions of steps run in constant stack:

```ruby
summed : (List(Nat), Nat) -> Nat
summed([], total) -> total
summed([x, *xs], total) if x > 100 then summed(xs, total)
summed([x, *xs], total) -> summed(xs, total + x)
```

So does a call that adds to its result, with no total to carry:

```ruby
summed : List(Nat) -> Nat
summed([]) -> 0
summed([x, *xs]) -> x + summed(xs)
```

Where the operations on the result are all sums, all products, or all one
bitwise operation, their order does not matter, so the compiler keeps a
running total and jumps. `1 + 3 * steps(n)` mixes two, so each call waits
for the next. So does a walk down a tree, `1 + size(left) + size(right)`.

A walk that leaves early returns instead of calling itself again, or folds
with `fold_until`, whose step returns `Continue(state)` or `Stop(state)`.

## `&` and `|`

On `Bool`, `&` and `|` join conditions, and evaluate their right side only
where the left has not decided. A program may rely on that: this parity
check terminates only because `|` skips `odd(n - 1)` at zero, since `0 - 1`
is `0` for a `Nat`.

```ruby
even : Nat -> Bool
even(n) -> n == 0 | odd(n - 1)

odd : Nat -> Bool
odd(n) -> n != 0 & even(n - 1)
```

The connective is the operator, not the function. `a.or(b)` and
`Bool.or(a, b)` are ordinary calls of the definitions in `bool.fn`, and
evaluate both arguments first, as every call does. On any other type, `&`
and `|` are ordinary calls of the type's `and` and `or`.

The right side of a connective may be skipped, so `?`, an effect, and a
binding of the body's names are each rejected there. The right side sees
the names a test on the left binds, because it runs only where the test
passed.

## Rationale

### Why strict rather than lazy?

Lazy evaluation, as in Haskell, evaluates a value only when it is first
needed. That needs a thunk for every suspended value, a cell to update
once it is forced, and a runtime that forces it. Strict evaluation needs
none of these: a value exists when it is matched.

The memory model depends on that. Reference counting and in-place reuse
([memory](machine/memory.md)) work on data that exists, and a value is
freed or reused at a point the compiler can see. A suspended computation
keeps what it reads alive for as long as it waits.

The compiler recovers much of what laziness is used for. Fusion runs a walk
that builds a list together with the walk that destructures it, so the
intermediate list is never built, and stops the producer where the consumer
stops. Pruning drops a walk whose result is unused. Constant folding
evaluates closed calls during compilation, within a budget.

The cost is that work the optimizer misses is done: `select` evaluates
both candidates, and an unfused pipeline builds its intermediate lists.
There are no infinite lists and no memoized lazy values. The recourse is
`if` where a choice should skip work, and a walk carrying explicit state
where demand is part of the algorithm.

### Why pure?

Purity is what allows unneeded work to be left out. A computation that
reaches no host call only produces its result, so where nothing needs the
result, dropping it changes nothing a program can observe. If any call
could write to a file, every call would have to be kept.

It also keeps a program readable in pieces. A call cannot change what it
is passed, so only a line `order = …` changes `order`. Every effect is
marked with `!` where it is called, and needs the `Host` passed to it, so a
reader can see which calls have effects.

The cost is that mutation is not a language feature. A step is written
whole, `order = order.append(node)`, and effects need `Host` passed to
them. In-place update is the compiler's job: a list with one owner is
written in place.

### Why evaluate a constant once?

A program reads as though a constant were a value, and the compiler treated
it as a call. A definition with no parameters was evaluated at every use,
and inlining copied its body into the walks that named it. CRC-32's
256-entry table, named inside the byte walk, was built once for each byte,
and ran about 500 times slower than with the table bound once and passed down by
hand. Nothing in the source showed the need for that workaround. Haskell's
and OCaml's top-level values are evaluated once as well.

### Why before what reads it, rather than on first use?

Evaluating a constant on first use needs a place that is written as the
program runs, a test at every read of whether it is filled, and that place
on every target: a global in wasm32's linear memory, a reserved address in
the 6502's image. That would be the one write to shared state in a pure
language, below the stages that reason about purity.

A constant passed down needs nothing from the stages below. It is an
ordinary value bound in the entry and passed as a parameter, so a step of a
walk reads it from a register. Where only one arm of the entry reads it,
the binding moves into that arm, and a run on another path does not pay for
it.

The cost is a constant that some paths read and others do not, where no
single arm contains them all. It is evaluated on every run, needed or not,
as a strict language's top-level bindings are. A large one read only by a
rare path is built anyway, and one that never returns hangs the program.
The recourse is a definition with a parameter for what it depends on, which
is evaluated at each call.

### Why not keep a constant in a static place for the whole run?

A value laid out in the image has a count that marks it static, never
written and never freed ([memory](machine/memory.md#what-is-counted)). A
constant evaluated at run time would need a third kind: built and counted
at first, and then never freed. Passed down as a parameter, it needs none.
Its count means what any count means: a write in place copies it while it
has another owner, and it is freed once no running code can read it, so a
table needed only by the first half of a program is freed before the
second.

The cost is a parameter for every definition between the entry and the
reads. On the 6502, whose calls carry four values, it can make
a call spill.

### Why leave a constant read once where it is read?

So fusion still sees it. `total = List.range(n).map(f).sum()`, named once,
is fused with its reader into one walk that builds no list. Evaluated ahead
and passed down, the list would be built in full first. A constant named at
one place that runs at most once is evaluated at most once anyway.

### Why may unneeded work be left out?

The optimizer needs it, and needs nothing more. Fusion skips what a
producer would have built past the point where its consumer stops, and
pruning drops a walk whose result is unused. The rule makes both sound with
no proof that the skipped work would have terminated. It allows the
optimizer to skip work, and never to conclude that anything terminates, so
a walk that never ends is a hang, never a miscompile
([totality](totality.md) compares this with C++'s forward-progress
assumption).

The alternative was to make a hang fully observable: fuse only consumers
that read every element, and keep every walk a definition wrote. That is
sound without any rule, but it gives up optimizations on programs that
terminate to keep the behaviour of programs that do not.

The cost is that optimization can change whether a buggy program hangs: one
whose unneeded pure work never returns may hang unoptimized and finish
optimized. Only programs that are already wrong are affected, and a program
must not rely on either outcome.

### Why not check termination?

Faun checked it, as Ori does, and stopped on 2026-09-29. The guarantee
caught a real but rare class of bug and cost much more: step limits written
only for the checker, limits that turned a hang into a silently wrong
result, 8 to 41% of checking time, and rejections of programs that
terminate. The optimizer needed only the rule above. Faun gave up one
meaning for pure code: with every pure call known to return, the order of
evaluation could not be observed, the optimizer could move work as freely
as it skips it, and `&` and `|` would need no promised order. Exhaustive
matching remains mandatory, because every input must match a clause
([pattern matching](forms/pattern-matching.md)). [Totality](totality.md)
owns the decision, its measurements and the alternatives.

### Why are `&` and `|` on `Bool` a condition form, not calls?

A condition needs one. In `r is Ok(v) & v < 100` the right side reads a `v`
that exists only where the left passed, so it can be evaluated only there,
in any language, total or not. Once names flow along `&`, it chooses what
runs, as `if`, arms and leaving lines do. Promising the choice where
nothing is bound, as in `even` above, costs nothing more.

Only the operator chooses. A method call evaluates its arguments first,
with no exception, so calls keep one rule, and the special case is visibly
syntax. A strict `&` would give up names flowing along it and need a nested
`if` for each test. An `&` that is strict only where its left binds nothing
is a worse special case. [Totality](totality.md) compares this with a
language where the question could not be observed.

## History

- **2026-09-29:** termination stopped being checked, and the rule that
  unneeded pure work may be left out replaced the guarantee
  ([totality](totality.md)).
- **2026-11-03:** `&` and `|` on `Bool` promise to skip their right side.
  The methods `and` and `or` became ordinary calls.
- **2026-11-17:** a constant is evaluated once.
- **2026-12-07:** a function that adds to its own result runs in constant
  stack.

## Related

- [Totality](totality.md): what requiring every call to return gains and
  costs, and why Faun stopped checking it
- [Iteration](iteration.md): walks as tail calls, and why there are no
  loops
- [Effects](forms/effects.md): `!`, `Host` and the order of effects
- [Operators](forms/operators.md): operators as methods, `&` and `|`
- [Memory](machine/memory.md): reference counting and in-place reuse
- [Dependent types](dependent-types.md): why types never run code
