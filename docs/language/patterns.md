# Patterns, conditions and blocks

## Patterns

**A pattern is written as the expression that builds the value it matches:**
`Ok(v)`, `(a, b)`, `{name, *}`, `[x, *rest]`, `[*init, last]`, `"yes"`. Three
forms build nothing:

| Form              | Matches                                              |
| ----------------- | ---------------------------------------------------- |
| `0..9`, `_..-1`   | a range, both ends included                          |
| `==name`          | a value equal to a name already bound                |
| `name is pattern` | what the pattern does, and binds the whole value too |

**A name in a pattern always binds,** whatever is in scope. A list pattern
has one `*`. Alternatives, `A(n) | B(n)`, bind the same names.

**A pattern that cannot fail binds, and one that can is tested.** `(x, y) =
point` defines, so its names come first. `lookup(key) is Ok(v) else return 0`
asks, so the value comes first. A binding and a lambda's parameter must
match every value: a name, a tuple, a record, a type of one constructor.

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
test is known to have passed: along `&`, in the `then`, in a clause after its
guard, and below an `else return` line. Alternatives take parentheses, `x is
(A | B)`.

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
Its value is its last line, or `{}` after a binding. Any other line is a
binding, an [effect](effects.md), an early return, or an `is` or `if` whose
every branch is `{}` or an effect returning it.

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

They return from the clause or the lambda, not from the block. A `return`
cannot hide inside an expression.

## Binding again

`=` binds a name to the end of its block, at any type, whether or not it was
bound before. The earlier binding is shadowed, not changed, and is back after
the block. So a step is `order = order.append(node)`, and a binding inside a
branch is gone after it: write `x = if c then a else x`. A binding nothing
reads is a warning, which also catches a misspelled one.

## Coverage

Clauses and arms must cover every value, and the error shows one that is
missed. A clause that can never run is an error too.

- **A guard covers nothing,** and neither does a range, a string or `==name`.
  The recourse is an `else` or a last `_`.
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
- **Why does `==name` compare, and not a repeated name?** A repeated name
  compared at first, and was easy to miss among many parameters.
- **Why `->` before a body, and not `=`?** `=` was tried on the whole
  library. The two halves of a line blended, and a function's head looked
  like a binding.
- **Why not accept `list.get(2)` as certain where the compiler proves it?**
  A change in the optimizer could then stop a program compiling.
- **Why parentheses around a block?** Every item is then complete when it is
  parsed, with no rule about indentation, and braces are records.

## Open questions

- A lambda that calls itself, so a helper need not be passed its context.
- `expect` in a body, for an assumption checked in development.
