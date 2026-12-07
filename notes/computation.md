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

Effects happen in the order their lines are written. An effect stands on a
line of its own, or is bound to a name there; one inside an argument is
rejected with "effect `read_to_end!` needs its own line". So the lines of a
body are the order of its effects:

```ruby
main!(host) -> (
  host.println!("one")
  host.println!("two")
  host.exit!(0)
)
```

## Purity

A definition whose name does not end in `!` is pure: it computes a result
from its arguments and does nothing else. It cannot call an effect, which
is rejected with "`greet` cannot call the effect `println!`", and help to
rename it to `greet!`. Effects come only from the `Host` a program is passed
([effects](forms/effects.md)). `dbg` may write on standard error from pure
code, under `--debug`, as a help that is no part of what a program means
([debugging](forms/debugging.md)).

Nothing changes in place. `=` binds a name again, shadowing the binding
before it to the end of its block; it never changes a value, so `snapshot =
order` stays what it was when `order` is bound again, and a definition with
steps is as pure as one without.

## Unneeded work may be left out

A value is needed where the program's behaviour depends on it: it is passed
to a host call, it is the program's result, or a match deciding either of
those destructures it. A pure computation whose result is unused may be
left out. Here `spin` never comes back, and nothing reads `ignored`:

```ruby
spin : Nat -> Nat
spin(n) -> spin(n + 1)

main!(host) -> (
  ignored = spin(0)
  host.println!("finished")
  host.exit!(0)
)
```

The program may print `finished`, or may hang before it; a program must not
rely on either. Host calls are never left out, reordered or repeated.

The compiler can omit this work when it can prove the result is unused. A list read only for
its first element, from a definition joining what its own calls answer, is
built only as far as that: `models(formula).first()`, over a search
returning every model, stops at the first, the second branch searched only
where the first found none ([`head.rs`](../crates/barb/src/head.rs)).
So does a test of whether it is empty, a `filter` or a `map` read for its
first element, and a search over it that stops at what it accepts, as
`find`, `any` and `all` do: `!models(formula).is_empty()` and
`models(formula).filter(fits).first()` stop at the first model they need.

## A constant is worked out once

A definition taking nothing is a constant, and its body is evaluated at
most once a run, however often and wherever it is named. A table built by
a walk may be named inside the walk reading it:

```ruby
squares : List(Nat)
squares = List.range(1000).map(|n| n * n)

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> total(rest, sum + squares.get(n).ok_or(0))

expect total([1, 2, 3], 0) == 14
```

The compiler settles each constant that does work in one of three ways
([Barb](machine/barb.md)'s constants stage):

- One it can evaluate while compiling, within the budget constant folding
  has, is a known value, laid out in the image as a literal is.
- One named at one place that itself runs at most once, in no walk, is
  evaluated there, where it may be fused with what reads it.
- Any other is evaluated once, by the program's entry before the work
  that reads it, and passed to every definition reaching it as one more
  parameter.

A call whose arguments are all written where it is, and needs nothing
from the definition it is in, is a constant too, though not named as one:
`Regex.compile("err.*")` beside the match that uses it, in a definition a
walk calls for every line, returns the same every time. The compiler
lifts such a closed call, with the closed calls it reads, into a constant
of its own, and settles it as above, so it is compiled once, and two
written alike are one. A helper passed the pattern, `find("err.*", line)`
with `find(pattern, text)` compiling what it is passed, is copied for that
pattern where the copy has something to lift, so a pattern-string API
costs what writing the compile beside the match does. Only a closed call returning a structure, such as
a map, a record or a tagged value, is lifted: a number is folded where it
is written, and a list is better walked where it is read than built. A
closed call in a definition that runs at most once is left where it is.

A constant is pure, so all that can be seen of where it is evaluated is
time, and whether a run that never needs it can hang on it: one only some
paths read may be evaluated on a path that does not, and one that never
comes back then hangs the program there.

## Termination is not checked

A pure call either returns or never comes back. A needed call that never
comes back hangs the program there, after every host effect written before
it and before any written after. Replace `ignored` above with
`host.println!(spin(0).to_str())` and the program hangs. Recursion that
exhausts the stack is the target running out of room, outside what a
program means. On x86-64 Linux and on the 6502 the program says
`stack overflow` on standard error and exits with status 3; under wasmtime
the engine stops it with a trap. The 6502 holds 128 return addresses, so
there calls run out of room before they are 128 deep.

Nothing about stopping is rejected. Why, what it measured and what it cost
are in [totality](totality.md).

## Iteration is tail calls

Faun has no loops: a walk is a function calling itself, a fold, or a
library function ([iteration](iteration.md)).
A call whose answer is its caller's answer is a jump on every target, so a
step costs a jump and millions of steps run in constant stack:

```ruby
summed : (List(Nat), Nat) -> Nat
summed([], total) -> total
summed([x, *xs], total) if x > 100 then summed(xs, total)
summed([x, *xs], total) -> summed(xs, total + x)
```

So does one that adds to its answer, with no total to carry:

```ruby
summed : List(Nat) -> Nat
summed([]) -> 0
summed([x, *xs]) -> x + summed(xs)
```

Where what is done to the answer is all sums, all products, or all one
bitwise operation, the order it is done in does not matter, so the compiler
keeps a running total and jumps. `1 + 3 * steps(n)` mixes two, so each call
waits for the next. So does one walking down a tree, `1 + size(left) +
size(right)`: a call borrows each node from its caller, where a loop would
have to count a claim to it.

A walk that leaves early returns instead of calling itself again, or folds
with `fold_until`, whose step returns `Continue(state)` or `Stop(state)`.

## `&` and `|`

On `Bool`, `&` and `|` are the connectives that conditions are joined
with, and evaluate their right side only where the left has not decided.
A program may rely on that: this parity check stops only because `|`
skips `odd(n - 1)` at zero, since `0 - 1` is `0` for a `Nat`.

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
binding of the body's names are each rejected there, and names a test on
the left binds are seen on the right only because it runs only where the
test held.

## Rationale

### Why strict rather than lazy?

Lazy evaluation, as in Haskell, evaluates a value only when it is first
needed. That needs a thunk for every suspended value, a cell to update
once it is forced, and a runtime that forces it. Strict evaluation needs
none of these: a value exists when it is matched.

The memory model depends on that. Reference counting and in-place reuse
([memory](machine/memory.md)) work on data that exists, and a value is
freed or reused at a point the compiler can see. A suspended computation
holds what it reads for as long as it waits.

Much of what laziness is used for is recovered by the compiler instead.
Fusion runs a walk that builds a list together with the walk that takes it
apart, so the list in between is never made, and stops the producer where
the consumer stops. Pruning drops a walk whose result is unused.
Constant folding evaluates closed calls during compilation, within a
budget.

The cost is that work the optimizer misses is done: `select` evaluates
both candidates, and an unfused pipeline builds its intermediate lists.
There are no infinite lists and no memoized lazy values. The recourse is
`if` where a choice should skip work, and a walk carrying explicit state
where demand is part of the algorithm.

### Why pure?

Purity is what makes the rule above possible. A computation that reaches no
host call does nothing but produce its answer, so where nothing needs the
answer, dropping it changes nothing a program can see. If any call could
write to a file, every call would have to be kept.

It also keeps a program readable in pieces. A call cannot change what it
is passed, so only a line `order = …` changes `order`. Every effect is
marked with `!` where it is called, and needs the `Host` passed to it, so a
reader can see which calls touch the world.

The cost is that mutation is not a language feature. A step is written
whole, `order = order.append(node)`, and effects need `Host` threaded to
them. In-place update is the compiler's to find: a list nothing else holds
is written where it lies.

### Why work a constant out once?

Because a program reads as though a constant were a value, and the
compiler had made it a call. Before, a definition taking nothing was
evaluated at every call, and inlining copied its body into the walks that
named it: CRC-32's 256-entry table named inside the byte walk was built
once a byte, 6.3 seconds for 4 MB, 10 through a recursive walk, against
12 ms with the table bound once and passed down by hand. The workaround
was invisible from the source, so nothing told a programmer to reach for
it. Haskell's top-level values and OCaml's are evaluated once as well.

### Why before what reads it, rather than on first use?

Working a constant out on first use needs a place written as the program
runs, a test at every read of whether it is filled yet, and that place on
every target: a global in wasm32's linear memory, an address the 6502's
image sets aside, each with its own way to say it is not yet filled. That
is the one write to shared state a pure language would have, made below
the tiers that reason about purity.

Handing a constant down needs nothing from the tiers below: it is an
ordinary value bound in the entry and passed as a parameter, which a
definition passing it on as it came borrows, so a round of a walk reads
it for the cost of a register. Cleanup moves the entry's binding into the
one arm that reads it where only one does, so a run taking another path
does not pay for it.

The cost is a constant some paths read and others do not, where no single
arm holds them all: it is evaluated on every run that reaches the entry,
needed or not, as a strict language's top-level bindings are. A huge one
read only by a rare path is built anyway, and one that never comes back
hangs the program before the work that would have read it. The recourse is
to make it a definition taking what it depends on, which is evaluated
where it is called, every time.

### Why not hold a constant in a static place for the whole run?

A value laid out in the image before the run has a count marking it
static, never written and never freed
([memory](machine/memory.md#what-is-counted)). A constant evaluated as
the program runs would need a third kind: built and counted at first, and
then never freed. Passed down as a parameter it needs none. Its count
means what any count means: a write in place copies it while anything else
holds it, and it is freed once nothing still running can read it, so a
table needed only by the first half of a program is not held through the
second.

The cost is a parameter for every definition between the entry and the
reads, one more value each call carries; on the 6502, whose calls carry
four, it can be what makes a call spill.

### Why leave a constant read once where it is read?

So fusion still sees it. `total = List.range(n).map(f).sum()` named once is
fused with its reader into one walk that builds no list; evaluated ahead
and passed down, the list would be built in full first. A constant named
at one place, in a definition made at most once, is evaluated at most
once a run wherever it stands, so leaving it there costs nothing.

### Why may unneeded work be left out?

Because the optimizer needs it, and nothing more. Fusion skips what a
producer would have made past where its consumer stops, and pruning drops a
walk whose result is unused. Both only skip work nothing needs, and the
rule makes that sound with no proof that the skipped work would have
stopped. The rule allows the optimizer to skip work. It never
concludes that anything stops, so a walk that never ends is a hang, never a
miscompile ([totality](totality.md) weighs this against C++'s
forward-progress assumption).

The alternative was to make a hang fully observable: fuse only consumers
that read every element, and keep every walk a definition wrote. That is
sound without any rule, but gives up optimizations on programs that stop to
keep the behaviour of programs that do not.

The cost is that optimization can change whether a buggy program hangs: one
whose unneeded pure work never comes back may hang unoptimized and finish
optimized. Only programs that are already wrong are affected. The recourse
is the rule itself: a program must not rely on either outcome.

### Why not check termination?

Faun checked it once, as Ori does, and stopped on 2026-09-29. The guarantee
caught a real but rare class of bug and cost much more: step limits written
only for the checker, limits that turned a hang into a silently wrong
answer, 8 to 41% of checking time, and refusals of programs that stop. The
optimizer needed only the rule above. What Faun gave up is mostly one
meaning for pure code: with every pure call known to come back, the order
it runs in could not be observed, the optimizer could move work as freely
as it skips it, and `&` and `|` would need no promised order. Exhaustive
matching remains mandatory because every input must match a clause ([pattern matching](forms/pattern-matching.md)).
[Totality](totality.md) owns the decision, its measurements and the
alternatives weighed.

### Why are `&` and `|` on `Bool` a condition form, not calls?

Because a condition needs one. In `r is Ok(v) & v < 100` the right side
reads a `v` that exists only where the left held, so it can be evaluated
only there, in any language, total or not. Once names flow along `&`, it
chooses what runs, as `if`, arms and leaving lines do. Promising the
choice where nothing is bound too, as in `even` above, costs nothing more.

Only the operator chooses. A method call evaluates its arguments before it
is made, with no exception, so the rule for a call stays one rule, and the
special case is visibly syntax. Making `&` strict instead would mean
giving up names flowing along it, and nesting an `if` for each test, or
making `&` strict only where its left binds nothing, which is a worse
special case. The [totality](totality.md) note weighs this against a
language where the question could not be observed.

## History

- **2026-12-07:** a function adding to its own answer is a loop, so it takes
  no stack: `n + triangle(n - 1)` ran out three million deep, and runs a
  hundred million deep. On the 6502, a recursion filling the hardware stack
  exactly was taken for one with it empty, and ran on over its own return
  addresses; it now says `stack overflow`.

- **2026-09-29:** termination stopped being checked, and the rule that
  unneeded pure work may be left out replaced the guarantee fusion and
  pruning had relied on ([totality](totality.md)). Building a program whose
  needed call never comes back showed two machine-tier passes needed more
  than the rule: pruning dropped a loop that never breaks, leaving its
  function with no end, and lowering turned a definition iterating only by
  calling itself into a loop in its caller with the caller's instructions
  after it. Both now keep code reached only because something never comes
  back: `ir/prune.rs` keeps a loop that never breaks and an `if` with an arm
  that never comes back, and `once_round` in `ir/lower.rs` leaves such a
  definition a function.
- **2026-10-04:** when `if` was built, `&` and `|` on `Bool` began working
  out their right side only where the left had not decided, though the
  termination decision still said a program must not rely on it.
- **2026-11-03:** the skip was promised and given to the operators. Until
  then the compiler found `and` and `or` by name, so every spelling skipped;
  since, `a.and(b)`, `a.or(b)` and `Bool.and(a, b)` are ordinary calls.
- **2026-11-17:** a constant came to be evaluated once. Until then a
  definition taking nothing was evaluated at every call, and CRC-32's
  table named in its byte walk was built once a byte
  ([compression](compression.md)); now the constants stage folds it, leaves
  it where it runs once, or has the entry work it out and hand it down.

## Related

- [Totality](totality.md): what requiring every call to come back buys and
  costs, and why Faun stopped checking it
- [Iteration](iteration.md): walks as tail calls, and why there are no
  loops
- [Effects](forms/effects.md): `!`, `Host` and the order of effects
- [Operators](forms/operators.md): operators as methods, `&` and `|`
- [Memory](machine/memory.md): reference counting and in-place reuse
- [Dependent types](dependent-types.md): why types never run code
