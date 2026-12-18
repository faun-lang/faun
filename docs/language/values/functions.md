# Functions

This note owns how Faun writes and passes functions: definitions as a
signature and clauses, values written `name = value`, lambdas, sections,
and callbacks, which are passed into a call and never stored. What a
clause's patterns match belongs to
[pattern matching](../forms/pattern-matching.md), and a type's own
functions to [methods](../forms/methods.md).

## Definitions, values and lambdas

- **A definition** is an optional signature and one or more clauses.
  Without a signature the type is inferred ([types](../types.md)).
- **Calls are uncurried.** A call passes every argument at once. There are
  no default, named or variadic arguments.
- **A value** is a definition of no parameters, written `name = value` and
  used by its name alone, at the top level, in a type's block or in a
  `where` bound, `a.zero : a`. A function needs a parameter: `zero() -> 0`
  is rejected, and so is the call `zero()` of a value.
- **A lambda** is `|patterns| body`, written as a call's argument or bound
  to a name in a body. It takes one parameter or more, and each is a
  pattern that matches every value it can be passed, such as `|(a, b)|`,
  `|Box(n)|` or `|f is Finder(s)|`
  ([pattern matching](../forms/pattern-matching.md)). It reads the names
  around it and assigns none of them. `?` inside a lambda returns from the
  lambda.
- **A lambda bound to a name,** `scaled = |v| v * 2 + k`, is called,
  `scaled(3)`, or passed, `xs.map(scaled)`, and used nowhere else. Each use
  is the lambda written in its place, reading the names it read where it was
  bound, so it costs what writing it there costs. It cannot call itself, and
  it calls no effect, since a call of a name without `!` runs none.
- **A lambda calls effects** only where the parameter it is passed for has
  a `=>` type ([effects](../forms/effects.md)).

## Sections

A section is `.member…` written as a call's argument. It is a lambda of one
unwritten parameter whose body is a chain of members, calls and `?` on that
parameter: `.cost` is `|x| x.cost`, and `.trim().len()` is
`|x| x.trim().len()`. A section stops before an operator, so `.damage >= 5`
is rejected. A section inside a section's arguments is a separate section,
and reads its own argument. A section follows the rule of a dot
([methods](../forms/methods.md#type-blocks)): `.len` reads a field and
`.len()` calls a method, so `xs.map(.len())` calls `len` on each. A
section never names a tuple's position ([tuples](tuples.md)).

## Callbacks

A parameter may have a function type, and a call passes a named function, a
constructor or a lambda there. Functions are second-class: a function is
passed directly into a call and used nowhere else. A function cannot be
stored in a list or a constructor, or returned. A lambda bound to a name is
not a function value: each use is the lambda written there.

A function parameter whose type has `=>` is an effectful callback. Its
rules, and why they stop short of effect polymorphism, are in
[effects](../forms/effects.md).

Every function value is known where it is passed. So a definition taking a
function is compiled once for each set of callbacks it is called with, and
a call of its parameter is a direct call. No function value and no closure
exists at run time. `faun emit barb` shows the copies.

A recursive call that wraps the callback it was passed in a new lambda,
`nest(Succ(n), f) -> nest(n, |x| f(x) + 1)`, is rejected at the lambda.
Wrapping a callback once is accepted: `twice(n, f) -> apply(n, |x|
f(f(x)))` builds.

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
([architecture](../../compiler/architecture.md)).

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

### Why may a lambda be bound to a name, but not a function?

A lambda used twice, or too long for an argument, reads better named. Its
name is not a value: resolution writes the lambda in place of each call and
each argument that names it, reading the locals that were in scope where it
was bound, so a name bound again later does not change it. `faun emit`
shows the same program as the lambda written at each use. So no closure
exists, and every rule for a lambda passed in place applies to it.

The limits keep that true. A name bound to a lambda cannot be stored,
returned, read as a member or bound to another name, since that would be a
function value. Its body cannot name itself, which would need a recursive
closure. It cannot call an effect, because `f(x)` has no `!` to show one.
A lambda bound at the top level would be a value that is a function, which
stays rejected.

### Why reject a callback wrapped again in each recursive call?

The compiler builds one definition for each set of callbacks, and the
wrapped callback is a new set in each call: the lambda captures the callback
it was passed, which captured the one before. Building them would never
finish. This is not a termination check, which Faun does not have
([computation](../computation.md#why-not-check-termination)). It is a limit
on what can be compiled. The recourse is to recurse on data. A type
`Wrap : [Plain, Plus1(Wrap)]` says what to call, each recursive call passes
`Plus1(wrap)` in place of a new lambda, and one method of `Wrap` walks the
chain and calls the callback.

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
a call the same way. Records cover the cases these features serve. A record
parameter names its arguments, a record update supplies defaults,
`columns({indent: 4, *plain})`, and a list takes any number.

The cost is noise at the call: a record literal is longer than keyword
arguments, and an omitted field is a type error, not a default.

### Why are values not nullary functions?

Nothing else in Faun is a function of nothing: a lambda takes at least one
parameter and a function type at least one type. Faun is pure, so a program
cannot observe whether a value is evaluated once or at each use. Before
values, the corpus had 178 constants and `zero`s written `name() -> …` and
used with `()` at every use. An effect cannot hide behind the notation,
since a value's name takes no `!`.

The cost is that a value cannot be a function: `f = |x| x` does not parse
at the top level, and `f = g` is rejected. Inside a body, `f = |x| x` names a
lambda, which is written in place of each use.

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
- **2026-12-14:** a lambda came to be bound to a name in a body,
  `scaled = |v| v * 2 + k`, and called or passed by it. It cannot call
  itself.
- **2026-12-14:** a lambda's parameter came to name the whole value it
  destructures, `|f is Finder(s)|`, as a clause's parameter could.
- **2026-12-16:** a section without parentheses, `.len`, stopped calling a
  method of one parameter, and reads only a field.

## Related

- [Types](../types.md): inference, `where` bounds, and specialization by type
- [Methods](../forms/methods.md): functions in a type's block, and derived
  members
- [Pattern matching](../forms/pattern-matching.md): clause heads, guards
  and coverage
- [Computation](../computation.md): strict evaluation, and why termination
  is not checked
- [Effects](../forms/effects.md): `!` definitions and capabilities
