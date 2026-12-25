# Patterns, conditions and blocks

## Patterns

**A pattern is written as the expression that builds the value it matches:**
`Ok(v)`, `(a, b)`, `{name, *}`, `[x, *rest]`, `[*init, last]`, `"yes"`. Three
forms build nothing:

| Form              | Matches                                              |
| ----------------- | ---------------------------------------------------- |
| `0..9`, `_..-1`   | a range, both ends included                          |
| `==name`          | a value equal to a name already bound or defined     |
| `name is pattern` | what the pattern does, and binds the whole value too |

`==name` compares a part. It cannot be the whole pattern after `is` or in an
arm, or stand in an alternative.

**A name in a pattern always binds.** It is never compared with a definition
of that name. A list pattern has one `*`. Alternatives, `A(n) | B(n)`, bind
the same names.

**A pattern that cannot fail binds, and one that can is tested.** `(x, y) =
point` defines, so its names come first. `lookup(key) is Ok(v) else return 0`
asks, so the value comes first.

**A binding and a lambda's parameter must match every value,** by the check
that decides whether arms [cover](#coverage) theirs. A name does, and so do
`(x, y)` and the only constructor of a type. Alternatives do together:

```ruby
Shape : [Circle(Nat), Square(Nat)]

size : Shape -> Nat
size(shape) -> (
  (Circle(n) | Square(n)) = shape
  n
)

expect [Circle(1), Square(2)].map(|(Circle(n) | Square(n))| n) == [1, 2]
```

A tag added to `Shape` makes both errors that name it. In a lambda's
parameter alternatives need parentheses, since `|` ends the parameters.

## Conditions

A choice is written one way, as a value, a clause's guards or an arm's:

```ruby
sign : Int -> Str
sign(n)
  if n < 0 then "negative"
  if n == 0 then "zero"
  else "positive"

expect sign(-3) == "negative"
```

There is no `else if`: the next condition is another `if`. A value needs its
`else`. A clause or an arm without one goes to the next clause or arm. An
`if` inside a condition or a result takes parentheses, since the lines below
would otherwise belong to it.

## Tests

`value is pattern` is a `Bool`. The names it binds are in scope wherever the
test is known to have passed: along `&`, in the `then` or the `return`, in a
clause after its guard, and below an `else return` line. After `a | b`, the
names that both sides bind are. Alternatives take parentheses, `x is (A | B)`.

**A name whose test might have failed is an error,** even where a definition
has that name. So in `r is Ok(limit) | limit > 8` the second `limit` is never
the constant, whether the test is on one side of `|`, after `!` or in an
argument. This holds to the end of the line or branch, and for a test in a
condition, for all that the condition decides: the `then`, the `else` and the
lines below a leaving line.

A test along the `&`s of a condition has failed or is not needed in the
`else`, so there, as after the `if`, the name is again the definition's.

`value is ( … )` chooses among arms:

```ruby
describe : Result(Nat, [Missing, Invalid(Nat)]) -> Str
describe(found) -> found is (
  Ok(0) then "nothing"
  Ok(n) if n < 10 then "few"
  Ok(_) then "many"
  Error(Missing) then "missing"
  Error(Invalid(code)) then "invalid ${code}"
)

expect describe(Ok(3)) == "few"
```

## Blocks

A block is lines in parentheses, and may stand wherever an expression may.
Its value is its last line, or `{}` after a binding or an early return. Any
other line is a binding, an [effect](effects.md), an early return, a call of
`dbg`, or an `is` or `if` whose every branch is `{}`, an effect returning it or
an early return.

**Leaving early** is a line of its own, or an arm's whole result:

```ruby
half : Str -> Result(Nat, [Malformed, Odd])
half(text) -> (
  n = Nat.from_str(text)?
  n % 2 == 0 else return Error(Odd)
  if n == 0 return Ok(0)
  Ok(n / 2)
)

expect half("8") == Ok(4)
expect half("7") == Error(Odd)
expect half("x") == Error(Malformed)
```

- **`condition else return value`** continues where the condition is true,
  with its names: `r is Ok(v) else return 0`.
- **`if condition return value`** leaves on a case.
- **`expr?`** leaves with an `Error`, or is what the `Ok` contains. Alone on
  a line, `checked(order)?` continues where that is `{}`.

They return from the clause, the lambda, the value definition or the `expect`,
not from the block. A `return` cannot hide inside an expression: a block, a
branch or an arm may have one where its value is a body's, a line's, a
binding's or a `return`'s, and not where it is an operand, an argument, an
element, a condition or a guard. `1 + ( … )` always adds.

## Binding again

`x = f(x)` gives a name its next value, in its own block. Anything else needs
a new name. So a name stands for one thing, which moves on a step at a time,
and the earlier value is then out of reach:

```ruby ignore
order = order.append(node)      # the next value of `order`
(seed, n) = random(seed)        # `seed` steps on, `n` is new
count = users.size()            # an error if `count` is bound: not a step
r is Ok(n) & m is Ok(==n)       # `==n` compares with the `n` before it
```

- **A step reads the earlier value,** on the right of `=`. The type may change.
- **A name's own block** is the one whose line binds it. A parameter's is its
  body, and what a test binds belongs to the block where it holds. A block
  inside cannot change what is outside it, so bind what it answers:
  `total = if c then total + x else total`.
- **A pattern or a parameter never binds a name that is bound around it.** It
  may have the name of a definition. Scopes side by side may share one: two
  arms, two lambdas or two clauses.
- **A binding or a parameter nothing reads is a warning,** which also catches a
  misspelled one. A name in a test or in a lambda's parameters may go unread.

## Coverage

Clauses and arms must cover every value, and the error shows one that is
missed. A clause or an arm that the unguarded ones above it leave nothing is an
error too.

- **A guard covers nothing,** and neither does a range, a string or `==name`.
  The recourse is an `else` or a last `_`.
- **A number, a string or a range is held against one pattern above it at a
  time.** `5` or `3..7` below `0..9` cannot run. `3..7` below `0..4` and `5..9`
  is accepted, and so is a number below `Succ(n)`, and a repeated `==name` or
  alternative.
- **A tag row destructured with no catch-all is closed,** so a caller cannot
  pass a tag nothing matches.
- **A case with no values is never missing:** `Ok(v) = r` is a binding where
  `r` is a `Result(a, [])`.

## Why?

- **Why must matches be exhaustive?** There is nowhere for a missed value to
  go without inventing a trap. A constructor added later breaks every match
  that ignores it.
- **Why `is`, and no `match`?** One operator asks one question, and grows
  arms without a new word. The value comes first because `expr is P` can fail
  and `P = expr` cannot.
- **Why may a binding have alternatives?** They were refused at first, and a
  binding took the only constructor of a type and nothing else. That was a
  second rule for what matches every value, stricter than the one for arms.
- **Why does `==name` compare, and not a repeated name?** A repeated name
  compared at first, and was easy to miss among many parameters.
- **Why is `x = f(x)` not mutation?** It makes a new value. A lambda or a
  record that holds the earlier one keeps it, and nothing outside the block
  sees the step.
- **Why not forbid binding again altogether?** It was tried twice. Each step
  then needs a name, and every earlier value stays in reach under its own,
  where using it by mistake nearly always compiles.
- **Why refuse the rest?** `count = users.size()` gives one name two meanings,
  `r is Ok(limit)` looks like a comparison with the `limit` in scope, and a
  step inside a lambda looks like a running total and is lost. One line and
  its block say whether it may bind a name, never what comes after.
- **Why `->` before a body, and not `=`?** `=` was tried on the whole
  library. The two halves of a line blended, and a function's head looked
  like a binding.
- **Why not accept `list.get(2)` as certain where the compiler proves it?**
  A change in the optimizer could then stop a program compiling.
- **Why parentheses around a block?** Every item is then complete when it is
  parsed, with no rule about indentation, and braces are records.

## Open questions

- `expect` in a body, for an assumption checked in development.
