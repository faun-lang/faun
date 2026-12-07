# Functions

This note owns how Faun writes and passes functions: definitions as a
signature and clauses, values written `name = value`, lambdas, and
callbacks, which are passed into a call and never stored. What a clause's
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

Calls are uncurried: a call passes every argument at once, so `add(1)` for
an `add` of two parameters is rejected. There are no default, named or
variadic arguments.

## Values

A definition of no parameters is a value, written `name = value` and used
by its name alone, at the top level or in a type's block:

```ruby
solar_mass : F64
solar_mass = 4.0 * F64.pi * F64.pi
```

A function needs a parameter: `zero() -> 0` is rejected, and so is the call
`zero()` of a value. The same applies to a type's value, `Vec3.zero`, and to one that a `where` bound
names, `a.zero : a`. The head is one name: a pattern before `=` is rejected,
and so is an effect's name, since a value is not an effect.

## Lambdas

A lambda is `|patterns| body`, and is written only as a call's argument. It
takes one parameter or more. Each is a pattern that matches every value it
can be passed, so a tuple or record may be destructured but `(1 | 2)` is
rejected.
Its body is an expression or a block:

```ruby
summed : List(Nat) -> Nat
summed(xs) -> xs.fold(0, |total, x| (
  doubled = x * 2
  total + doubled
))
```

A lambda reads the names around it. Its own `=` binds only its own names:
assigning `total = total + x` to a name of the enclosing body is rejected.
`?` inside a lambda returns from the lambda, not from the clause it is
written in:

```ruby
doubled : List(Str) -> Result(List(Nat), [Malformed])
doubled(texts) -> texts.try_map(|text| Ok(Nat.from_str(text)? * 2))
```

A lambda calls effects where the parameter it is passed for has a `=>` type:
`names.each!(|name| host.println!(name))`. Passed to a pure definition it is
pure: `names.map(|name| host.println!(name))` is rejected, as `map` calls no
effect ([effects](../forms/effects.md)).

## Sections

A section is `.member…` written as a call's argument. It is a lambda of one
unwritten parameter whose body is a chain of members, calls and `?` on that
parameter. `.cost` is `|x| x.cost`, and `.trim().len()` is
`|x| x.trim().len()`:

```ruby
gear = [{cost: 8, damage: 4}, {cost: 74, damage: 8}, {cost: 10, damage: 5}]

expect gear.map(.cost) == [8, 74, 10]
expect [[1, 2], [3]].map(.map(.add(1))) == [[2, 3], [4]]
expect gear.filter(.damage.cmp(5).ge()).map(.cost) == [74, 10]
```

A section stops before an operator. `.damage >= 5` is rejected: write the
chain `.damage.cmp(5).ge()` or the lambda `|x| x.damage >= 5`. A section inside a section's arguments is a separate
section, and reads its own argument. A lambda is written where the argument
is read twice, `|n| n > 2 & n < 5`, or is not first, `|x| f(x)`. A section
names a field or a method, never a tuple's position: `.0` is rejected as
`pair.0` is ([tuples](tuples.md)). A section is a lambda, so it calls an
effect only where a lambda may, and its `?` returns from it.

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

Functions are second-class: a function is passed directly into a call and
used nowhere else. Each of these is rejected:

| Written                             | Rejected because                   |
| ----------------------------------- | ---------------------------------- |
| `f = twice`, `fs = [double]`        | a function cannot be bound         |
| `pick : Bool -> (Nat -> Nat)`       | a function is not returned         |
| `Handler : [Handler((Nat -> Nat))]` | a constructor contains no function |
| `inc = \|x\| x + 1`                 | a lambda is only an argument       |
| `True.select(twice, half)(3)`       | `select` would return the function |

### Effectful callbacks

A function parameter whose type has `=>` is an effectful callback, named
with a `!` in clauses and lambdas alike, `|word, say!| say!(word)`. Only an
effect takes one, calls it and passes it on. A named effect, a lambda or a
pure function is passed for it. The rules, and why they stop short of effect
polymorphism, are in [effects](../forms/effects.md).

### One definition for each set of callbacks

Every function value is known where it is passed. So a definition taking a
function is compiled once for each set of callbacks it is called with, and
a call of its parameter is a direct call. No function value and no closure
exists at run time. `faun emit barb` shows the copies.

### What cannot be compiled

A recursive call that wraps the callback it was passed in a new lambda
would need a new definition for every call, so it is rejected at the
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

Wrapping a callback once is accepted: `twice(n, f) -> apply(n, |x|
f(f(x)))` builds. Only the chain that grows with each call is rejected. The
recourse is a type whose values say what to call:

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

### Why are functions passed but never stored?

Every call is then direct. A stored function is a closure: a record of what
it captured, allocated, reference-counted, and called through an indirect
jump that the optimizer cannot see past. A passed function is known at its
call site, so the optimizer reads the callback's body as if it were written
in place. Range analysis and inlining work on code they can see.

It also keeps every value first-order data. A value containing no function
has an equality, an order, a text and a hash that follow from its type,
which is how structural records, tuples and tags have them undeclared
([methods](../forms/methods.md)). Every target receives a first-order IR
([architecture](../machine/architecture.md)).

Faun tried closures first. Every function value of one type was a
constructor of one closure type, and every call of a function parameter
went through one `apply` that matched on it, so `count` called `apply` and
not the lambda it was passed.

The cost: a callback cannot be stored in a record, a combinator cannot
return a function, and a list cannot contain behaviours. In the
rock-paper-scissors arena (`examples/rps-arena`), `play` is generic over
any two player types through a `where` bound, but a tournament needs a
list, so every bot is a constructor of one sum `Bot` whose methods forward
to each bot's own. The recourse for a table of functions is a sum of
commands and a method that runs one:

```ruby
Op : [Double, Add(Nat)].(
  run : (Op, Nat) -> Nat
  run(Double, n) -> n * 2
  run(Add(k), n) -> n + k
)

expect [Double, Add(3), Double].fold(1, |n, op| op.run(n)) == 10
```

Unlike a list of closures, the sum can be compared, printed and matched
exhaustively. Each set of callbacks also costs a copy of the definition
that takes it, so code grows with the number of distinct callbacks a
program passes.

### Why reject a callback wrapped again in each recursive call?

The compiler builds one definition for each set of callbacks, and the
wrapped callback is a new set in each call: the lambda captures the callback
it was passed, which captured the one before. Building them would never
finish. This is not a termination check, which Faun does not have
([computation](../computation.md#why-not-check-termination)). It is a limit
on what can be compiled. The recourse is to recurse on data, as `Wrap` does
above: the chain becomes a value the program builds, and one `call` walks
it.

### Why no currying or partial application?

A partially applied function is a stored function: `add(1)` would be a
closure over the `1`. A definition also has one arity. A method is found by
its receiver and called with all its arguments, and a `where` bound names a
member with its whole type, `a.add : (a, a) -> a`. A call that omits an
argument is an error at that call, not a function value that fails
somewhere else. The recourse is a lambda that says what it fixes,
`xs.map(|x| add(1, x))`. The cost is point-free style.

### Why no default, named or variadic arguments?

Every call states every argument, so the reader and method resolution read
a call the same way. Records cover the cases these features serve. A record parameter names its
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
arguments, and an omitted field is a type error, not a default.

### Why are values not nullary functions?

Nothing else in Faun is a function of nothing: a lambda takes at least one
parameter and a function type at least one type. Faun is pure, so a program
cannot observe whether a value is evaluated once or at each use. Before
values, the corpus had 178 constants and `zero`s written `name() -> …` and
used with `()` at every use. An effect cannot hide behind the notation,
since a value's name takes no `!`.

The cost is that a value cannot be a function: `f = |x| x` does not parse,
and `f = g` is rejected.

### Why not keep `name()`, or allow both?

Keeping `name()` costs `()` at every use of every constant, and reads as a
function of nothing. Allowing both would give one thing two spellings.
Evaluating values once at load was also considered. It means nothing
different in a pure language, and a compile-time constant is already
folded.

### Why have sections when a lambda says the same?

A fifth of the corpus's one-parameter lambdas only read a member of their
parameter, and a tenth are a bare field or a method of no arguments, `|gear|
gear.cost`, where the name says nothing the member does not. A section
drops the name and keeps the member.

Ori had sections and removed them as a second spelling with three rules of
its own. A bare member took its arity from the slot it filled, so `.mul`
could be a function of two. A call's written arguments could be filled from
outside them, so `.equals()` consumed an argument its parentheses never
showed. Inference had forms for sections that it had to materialise. Faun's
sections have none of these: a section always has one parameter, its
written arguments are all it is passed, and the parser turns it into a
lambda. The cost is a second spelling for some lambdas.

### Why does a section stop before an operator?

If an operator could follow a chain, the names after it, `.target > cell`,
would come from around the call, with nothing to distinguish them from the
part read from the argument. The argument would also have to be first, so
`.damage >= 5` would be a section and `5 <= .damage` would not, and
`.low <= .high` would be rejected as a second section. A chain bounds
itself: each step reads what the previous step returned. Every operator is
a method, so a chain can call one, `.equals(3)` or `.cmp(5).ge()`, and a
lambda writes the rest. Allowing more later would only accept programs
that are rejected today.

### Why may a lambda not assign the names around it?

The definition a lambda is passed to may call it any number of times, or
never. An assignment to a name outside it would have no single meaning
after the call. The lambda returns the new value instead, and the enclosing
code assigns: `total = xs.fold(total, |t, x| t + x)`.

## History

- **2026-10-02:** values replaced definitions of no parameters, `pi() ->
  3.14159`.
- **2026-12-01:** sections were added.

## Related

- [Types](../types.md): inference, `where` bounds, and specialization by type
- [Methods](../forms/methods.md): functions in a type's block, and derived
  members
- [Pattern matching](../forms/pattern-matching.md): clause heads, guards
  and coverage
- [Computation](../computation.md): strict evaluation, and why termination
  is not checked
- [Effects](../forms/effects.md): `!` definitions and capabilities
