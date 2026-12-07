# Functions

This note owns how Faun writes and passes functions: definitions as a
signature and clauses, values written `name = value`, lambdas, and
callbacks, which are passed into a call and never held. What a clause's
patterns match belongs to [pattern matching](../forms/pattern-matching.md),
and a type's own functions to [methods](../forms/methods.md).

## Definitions

A definition is an optional signature and one or more clauses. A clause is
a head of patterns, then `->` and a body: one expression, or a block of
lines in parentheses. In place of `->` it may have
[conditions](../forms/pattern-matching.md#conditions), each with its result.

```ruby
gcd : (Nat, Nat) -> Nat
gcd(a, 0) -> a
gcd(a, b) -> gcd(b, a % b)
```

A function type writes its parameters in parentheses, `(Nat, Nat) -> Nat`,
or one alone, `Nat -> Nat`. Without a signature the type is inferred, `where`
bounds and all; [types](../types.md) owns inference and `_` in signatures.

Calls are uncurried: a call hands over every argument at once. `add(1)` for
an `add` of two parameters says "`add` takes 2 arguments, but 1 was given",
with help to write a lambda that passes the rest later, and `n.max(2, 3)` says
"`max` takes 1 argument, but 2 were given". There are no default, named or
variadic arguments: `add(a: 1, b: 2)` does not parse.

## Values

A definition of no parameters is a value, written `name = value` and used
by its name alone, at the top level or in a type's block:

```ruby
solar_mass : F64
solar_mass = 4.0 * F64.pi * F64.pi
```

`zero() -> 0` is rejected with "a definition of no parameters is a value:
`zero = ...`", and `zero()` with "`zero` is a value, not a function". The
same holds for a type's value, `Vec3.zero`, and for one a `where` bound
gives, `a.zero` where the bound is `a.zero : a`. The head is one name: a
pattern before `=` is rejected, and so is an effect's name, since a value is
no effect. A value's expression may start on the line after `=`, as a body
may after `->`. Below name resolution a value is still a definition of no
parameters, and a use of it is a call.

## Lambdas

A lambda is `|patterns| body`, and stands only as a call's argument. It
takes one parameter or more, each a pattern that matches whatever it is
passed, so a tuple or record may be destructured but `(1 | 2)` is rejected.
Its body is an expression or a block:

```ruby
summed : List(Nat) -> Nat
summed(xs) -> xs.fold(0, |total, x| (
  doubled = x * 2
  total + doubled
))
```

A lambda reads the names around it. Its own `=` binds only its own names:
assigning `total = total + x` to a name of the body around it is rejected,
since whatever calls the lambda may call it any number of times. `?` inside
a lambda returns the lambda, not the clause it is written in:

```ruby
doubled : List(Str) -> Result(List(Nat), [Malformed])
doubled(texts) -> texts.try_map(|text| Ok(Nat.from_str(text)? * 2))
```

A lambda calls effects where the parameter it is passed for has a `=>` type:
`names.each!(|name| host.println!(name))`. Passed to a pure definition it is
pure: `names.map(|name| host.println!(name))` is rejected, as `map` calls no
effect ([effects](../forms/effects.md)).

## Sections

A section is `.member…` written as a call's argument: a lambda of one
parameter it does not write, a chain of members read from the argument it
is passed, through further members, calls and `?`. `.cost` is `|x|
x.cost`, and `.trim().len()` is `|x| x.trim().len()`:

```ruby
gear = [{cost: 8, damage: 4}, {cost: 74, damage: 8}, {cost: 10, damage: 5}]

expect gear.map(.cost) == [8, 74, 10]
expect [[1, 2], [3]].map(.map(.add(1))) == [[2, 3], [4]]
expect gear.filter(.damage.cmp(5).ge()).map(.cost) == [74, 10]
```

A section stops before an operator. `.damage >= 5` is rejected with the
method a chain may call in its place, `.damage.cmp(5).ge()`, and the
lambda, `|x| x.damage >= 5`. A section in a section's arguments is its
own, reading the argument passed to it. Where the argument continues past
its chain, is read again, `|n| n > 2 & n < 5`, or stands anywhere but
first, `|x| f(x)`, the lambda is written. A section names a field or a
method, never a tuple's position: `.0` is rejected as `pair.0` is
([tuples](tuples.md)). Being a lambda, a section calls an effect
only where a lambda may, and its `?` returns it.

The parser makes a section the lambda it stands for, its parameter named by
its own dot, which no written name can be, so nothing after parsing knows
sections exist.

## Callbacks

A parameter may have a function type, and a call passes a named function, a
constructor, or a lambda there. Calling the parameter calls what was passed:

```ruby
bumped : (List(Nat), Nat -> Nat) -> List(Nat)
bumped(xs, f) -> xs.map(|x| f(x) + 1)

double : Nat -> Nat
double(n) -> n * 2

expect bumped([1, 2], double) == [3, 5]

wrapped : List(Nat) -> List(Result(Nat, [Bad]))
wrapped(xs) -> xs.map(Ok)
```

Functions are second-class: a function is passed straight into a call and
goes nowhere else. Each of these is rejected:

| Written                             | Refused because                     |
| ----------------------------------- | ----------------------------------- |
| `f = twice`, `fs = [double]`        | a function cannot be bound          |
| `pick : Bool -> (Nat -> Nat)`       | a function is not answered          |
| `Handler : [Handler((Nat -> Nat))]` | a constructor contains no function  |
| `inc = \|x\| x + 1`                 | a lambda stands only as an argument |
| `True.select(twice, half)(3)`       | `select` would hold the function    |

The last is caught after specialization, where `select`'s type variable is
filled with a function and its body would answer one.

### Effectful callbacks

A function parameter whose type has `=>` is an effectful callback, named with
a `!` in clauses and lambdas alike, `|word, say!| say!(word)`: only an
effect takes one, calls it as an effect, and hands it on. A named effect is
passed for it, or a lambda, or a pure function. The rules, and why they stop short of effect
polymorphism, are in [effects](../forms/effects.md).

### How a callback is compiled

Every function value is known where it is passed: a definition, a
constructor, a lambda written there, or a callback the caller was passed in
turn. So a definition taking a function is made once for each set of
callbacks it is called with, and calling its parameter becomes a direct
call of the callback. A lambda becomes a definition of its own, taking what
it reads from where it was written ahead of its parameters. No function
value is left at run time, and no closure is built.

In `bytes.count(|byte| ['a', 'e'].contains(byte))`, `count` hands its work
to `count_from`, which is made for this lambda alone: the callback
parameter is gone, and the membership test stands where the call of it was.
A second `count` with another lambda gets a second `count_from`;
`faun emit barb` shows both.

### What cannot be made

A recursive call that wraps the callback it was passed in a new lambda
would need a new definition every time round, so it is rejected at the
lambda:

```ruby
import std {Succ}

nest : (Nat, Nat -> Nat) -> Nat
nest(0, f) -> f(0)
nest(Succ(n), f) -> nest(n, |x| f(x) + 1)
```

```
error: this lambda wraps another one in each recursive call
  = note: the compiler builds a definition for each lambda, without end
  = help: pass data in place of the lambda, and choose the call from it
```

Wrapping a callback once is fine: `twice(n, f) -> apply(n, |x| f(f(x)))`
builds. Only the chain that grows each round is rejected. The data that says
what to call is a type of its own:

```ruby
import std {Succ}

Wrap : [Plain, Plus1(Wrap)].(
  call : (Wrap, Nat -> Nat, Nat) -> Nat
  call(Plain, f, x) -> f(x)
  call(Plus1(inner), f, x) -> inner.call(f, x) + 1
)

nest : (Nat, Nat -> Nat, Wrap) -> Nat
nest(0, f, wrap) -> wrap.call(f, 0)
nest(Succ(n), f, wrap) -> nest(n, f, Plus1(wrap))
```

## Rationale

### Why are functions passed but never held?

Because then every call is direct. A held function is a closure: a record
of what it captured, allocated, reference-counted, and called through an
indirect jump that the optimizer cannot see past. A passed function is
known at its call site, so specialization copies the callee for it and the
optimizer reads the callback's body as if it were written in place. Range
analysis, inlining and the recognition of known shapes, such as a list's
`len`, all work on code they can see.

It also keeps every value first-order data. A value holding no function has
an equality, an order, a text and a hash that follow from its type, which
is how structural records, tuples and tags get them without being asked
([methods](../forms/methods.md)). Resource checking and pattern compiling
run on a program with no function values in it, and every target is passed
a first-order IR ([architecture](../machine/architecture.md)).

Faun tried the other way first. Every function value of one type was a
constructor of one closure type, and every call of a function parameter
went through one `apply` matching on it, so `count` called `apply` rather
than the lambda it was passed. Specializing per callback set replaced that,
and the closure types and their lowering went.

The cost is real. A callback cannot be kept in a record, a combinator
cannot return a function, and a list cannot hold behaviours. The
rock-paper-scissors arena (`examples/rps-arena`) shows the price: its
`play` is generic over any two player types through a `where` bound, but a
tournament needs a list, so every bot is a constructor of one sum `Bot`
whose methods forward to each bot's own. The recourse for a table of
functions is a sum of commands and a method that runs one:

```ruby
Op : [Double, Add(Nat)].(
  run : (Op, Nat) -> Nat
  run(Double, n) -> n * 2
  run(Add(k), n) -> n + k
)

expect [Double, Add(3), Double].fold(1, |n, op| op.run(n)) == 10
```

Unlike a list of closures, the sum can be compared, printed and matched
exhaustively. Each callback set also costs a copy of the definition that
takes it, so code grows with the number of distinct callbacks a program
passes.

### Why refuse a callback wrapped anew each round?

Specialization makes one definition per set of callbacks, and the wrapped
callback is a new set each round: the lambda holds the callback it was
passed, which held the one before. Making them would never finish. This is
not a check that the program stops, which Faun does not make
([computation](../computation.md#why-not-check-termination)); that
decision kept this one refusal because it is about what can be compiled, not about stopping. The
recourse is to recurse on data, as `Wrap` does above: the chain becomes a
value the program builds, and one `call` walks it.

### Why no currying or partial application?

A partially applied function is a held function: `add(1)` would be a
closure over the `1`. Beyond that, a definition has one arity. A method is
found by its receiver and called with all its arguments, a `where` bound
names a member with its whole type, `a.add : (a, a) -> a`, and a call that
leaves an argument out is an error at that call, rather than a function
value flowing on to fail somewhere else. The recourse is a lambda that says
what it fixes, `xs.map(|x| add(1, x))`, at the cost of point-free style.

### Why no default, named or variadic arguments?

The same single arity: every call states every argument, so a call is read
the same way by the reader, by specialization and by method resolution.
Records cover the cases these features serve. A record parameter names its
arguments, a record update supplies defaults, and a list takes any number:

```ruby
Layout = {width: Nat, indent: Nat}

plain : Layout
plain = {width: 80, indent: 2}

columns : Layout -> Nat
columns({width, indent}) -> width - indent

expect columns({indent: 4, *plain}) == 76
expect [3, 4, 5].sum() == 12
```

The cost is noise at the call: a record literal is longer than keyword
arguments, and a field left out is a type error rather than a default.

### Why are values not nullary functions?

Nothing else in Faun is a function of nothing: a lambda takes at least one
parameter and a function type at least one type. Faun is pure, so whether a
value is evaluated once or at each use cannot be told. The corpus had 178
such definitions, constants and each type's `zero` or `empty`, all written
and used with `()` at every use, and defined with a head naming parameters
it does not have. An effect cannot hide behind the notation, since a value's
name takes no `!`.

The cost is that a value cannot be a function: `f = |x| x` does not parse,
since a lambda stands only as an argument, and `f = g` is rejected, as
binding a function always was. Moving to values changed every program at
once, which a script did.

### Why not keep `name()`, or allow both?

Keeping `name()` costs `()` at every use of every constant, and reads as a
function of nothing. Allowing both would give one thing two spellings, and
the change was small enough to make whole. Working values out once at load
was also weighed: it means nothing different in a pure language, and a
compile-time constant is already folded.

### Why have sections when a lambda says the same?

A fifth of the corpus's one-parameter lambdas only read a member of their
parameter, and a tenth are a bare field or a method of no arguments, `|gear|
gear.cost`, where the name says nothing the member does not. A section
drops the name and keeps the member.

Ori had sections and removed them once lambdas came back, as a second
spelling that carried three rules of its own: a bare member took its arity
from the slot it filled, so `.mul` could be a function of two; a call's
written arguments could be filled from outside them, so `.equals()`
consumed an argument its parentheses never showed; and inference had forms
for sections it had to materialise. Faun's takes none of them. A section is
always one parameter, its written arguments are all it is passed, and it is
a lambda before anything reads it, so the cost is the parser's alone. It
reads only where an argument begins, and its dot touches its member, so a
leading `.` that continues with a method chain on the line before is never
read as one.

### Why does a section stop before an operator?

An operator after a chain would take in the whole argument, and the names
past it, `.target > cell`, would come from around the call with nothing to
tell them from the part read from the argument. The value would also have
to stand first, so `.damage >= 5` would be a section and `5 <= .damage`
not, and comparing two of its members, `.low <= .high`, would be rejected
as a second section. A chain bounds itself: each step is read from what
the step before returned. Every operator is a method, so a chain can call
one, `.equals(3)` or `.cmp(5).ge()`, and a lambda writes the rest. Letting
a section go on past its chain would only make what is rejected now read,
so it can come later without changing what any program means.

### Why may a lambda not assign the names around it?

A lambda is called by the definition it is passed to, as many times as that
definition likes, perhaps none. An assignment to a name outside it would
have no single meaning after the call. The lambda returns the new value
instead, and the code around it assigns:
`total = xs.fold(total, |t, x| t + x)`.

## History

- **2026-10-02:** values, proposed, approved and built the same day. Until
  then a constant was a definition of no parameters, `pi() -> 3.14159`, used
  as `pi()`, `Vec3.zero()` and `a.zero()`. The corpus held 178 such
  definitions in 59 files; comparing n-body with the branching draft, whose
  `solar_mass`, `days_per_year`, `bodies` and `system` are constants,
  prompted the change. Rewriting the type-qualified uses needed the list of
  types' values, since `False.not()` is a method call on a constructor.
- **2026-11-10:** loops were removed ([iteration](../iteration.md)), and
  with them the error of `continue` and `break` in a lambda written
  inside a loop's body.
- **2026-12-01:** sections, `.member…` as a lambda of one parameter,
  prototyped, stopping before an operator, and the corpus's 80 lambdas
  that only call a chain on their parameter, on one line, written as
  sections. A callback taking another number of parameters than it is
  passed, a section or a lambda, is told so with the lambda to write.

## Related

- [Types](../types.md): inference, `where` bounds, and specialization by type
- [Methods](../forms/methods.md): functions in a type's block, and derived
  members
- [Pattern matching](../forms/pattern-matching.md): clause heads, guards
  and coverage
- [Computation](../computation.md): strict evaluation, and why stopping is
  not checked
- [Effects](../forms/effects.md): `!` definitions and capabilities
