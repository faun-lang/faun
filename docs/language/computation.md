# Computation

Faun evaluates expressions eagerly and runs effects in source order.
The compiler may omit unused pure computations. It evaluates a constant
at most once per run. A call in tail position replaces its caller, so
iteration is tail calls.

## Strict evaluation

Faun evaluates arguments before a call and evaluates block bindings in
source order. A conditional evaluates only the selected branch, a match
only the selected arm, and a definition only the selected clause.
`Bool.select` is an ordinary definition, so both of its candidates are
evaluated before it is called. `if` is the form that chooses.

Effects happen in the order they are written: lines in order, and within
a line left to right, inner before outer, so a call's arguments run before
the call. An effect is rejected only where it might be skipped, on the
right of `&` or `|` or in a guard, as a `?` is
([effects](forms/effects.md#effects)).

## Purity

A definition whose name does not end in `!` is pure: it computes a result
from its arguments and does nothing else. It cannot call an effect. Effects
come only from the `Host` a program is passed
([effects](forms/effects.md)). Under `--debug`, `dbg` may write to standard
error from pure code, and what it writes is not part of what a program
means ([debugging](forms/debugging.md)).

Nothing changes in place. `=` binds a name again and shadows the earlier
binding to the end of its block. It never changes a value.

## Unneeded work may be left out

A value is needed where the program's behaviour depends on it: it is passed
to a host call, it is the program's result, or a match deciding either of
those destructures it. A pure computation whose result is unused may be
left out. A program that binds a call that never returns to a name nothing
reads, and then prints a line, may print the line or may hang before it. A
program must not rely on either. Host calls are never left out, reordered
or repeated.

The compiler omits work only where it can prove the result is unused. A
list read only for its first element is built only that far, and a search
that stops at what it accepts stops the walk that feeds it.

## A constant is evaluated once

A definition with no parameters is a constant, and its body is evaluated at
most once in a run, however often and wherever it is named. A table may be
named inside the walk that reads it.

A constant the compiler can evaluate is a literal in the image. Any other
is evaluated where it is read, if that place runs at most once, or by the
program's entry before the code that reads it
([Barb](../compiler/barb.md)).

A call whose arguments are all written at the call, and which reads nothing
from its enclosing definition, is a constant too: a pattern compiled beside
the match that uses it, in a definition called for every line, is compiled
once. Only a closed call that returns a structure, such as a map, a record
or a tagged value, is lifted this way.

A constant is pure, so a program can observe only the time it takes, and
whether a run that never needs it hangs on it. A constant that only some
paths read may be evaluated on a path that does not read it, and one that
never returns then hangs the program.

## Termination is not checked

A pure call either returns or never returns. A needed call that never
returns hangs the program there, after every host effect written before it
and before any written after it. Recursion that exhausts the stack is the
target running out of memory, outside what a program means
([memory](../compiler/memory.md) says what each target does).

No program is rejected for not terminating. The reasons, the measurements
and the cost are in [totality](totality.md).

## Iteration is tail calls

Faun has no loops: a walk is a function calling itself, a fold, or a
library function ([iteration](iteration.md)).
A call in tail position replaces its caller. That is part of what the
call means, on every target, as skipping the right side is part of what
`&` and `|` mean: it decides whether a recursion of any depth runs. Any
number of such calls in a row run, between any functions, whether a
function calls itself or two functions hand the work to each other.

A call is in tail position when its result is its caller's result
unchanged: the body's last expression, either branch of an `if`, an arm of
a match, the right side of `&` or `|`, or a value given to `return`. A call
whose result is then converted, added to, compared or matched, including by
`?`, is not.

A call whose result is then used, such as `x + summed(xs)`, is not in
tail position, and the language promises nothing about how deep such a
recursion may go. What the compiler does with some of them is in
[Barb](../compiler/barb.md#calls-whose-result-is-added-to).

## `&` and `|`

On `Bool`, `&` and `|` join conditions, and evaluate their right side only
where the left has not decided. A program may rely on that: a parity check
written `even(n) -> n == 0 | odd(n - 1)` terminates only because `|` skips
`odd(n - 1)` at zero, since `0 - 1` is `0` for a `Nat`.

The connective is the operator, not the function. The methods `and` and
`or` are ordinary calls, and evaluate both arguments first, as every call
does. On any other type, `&` and `|` are ordinary calls of the type's `and`
and `or`.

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
([memory](../compiler/memory.md)) work on data that exists, and a value is
freed or reused at a point the compiler can see. A suspended computation
keeps what it reads alive for as long as it waits.

The compiler recovers much of what laziness is used for. Fusion runs a walk
that builds a list together with the walk that destructures it, so the
intermediate list is never built, and stops the producer where the consumer
stops. Fusion keeps the list's exit for running out of memory: where the
list it stands for is longer than any list the target can hold, the fused
walk exits with status 2 where building the list would have
([memory](../compiler/memory.md#where-counts-are-placed)), so a length still bounds
every position in the walk ([ranges](../compiler/ranges.md#why-does-memory-bound-a-length)).
A shorter list that would only have filled the heap is not built, so its
walk may finish. Pruning drops a walk whose result is unused. Constant folding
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
written and never freed ([memory](../compiler/memory.md#what-is-counted)). A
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
- **2026-12-08:** a call in tail position replaces its caller between
  functions, not only within one, and tail position is defined. Before,
  only a function calling itself did, and two functions handing work to
  each other overflowed the stack.
- **2026-12-18:** a call in tail position replacing its caller is stated
  as part of what the call means, beside `&` and `|` skipping their right
  side, and not as a promise about stack. The compiler's running total for
  a function adding to its own result moved to [Barb](../compiler/barb.md),
  since the language promises nothing about memory.

## Related

- [Totality](totality.md): what requiring every call to return gains and
  costs, and why Faun stopped checking it
- [Iteration](iteration.md): walks as tail calls, and why there are no
  loops
- [Effects](forms/effects.md): `!`, `Host` and the order of effects
- [Operators](forms/operators.md): operators as methods, `&` and `|`
- [Memory](../compiler/memory.md): reference counting and in-place reuse
- [Dependent types](dependent-types.md): why types never run code
