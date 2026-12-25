# Patterns, conditions and blocks

## Patterns

A pattern is written like the expression that builds the value it matches:
`Ok(v)`, `(a, b)`, `{name, *}`, `[x, *rest]`, `[*init, last]`, `"yes"`. Three
other forms exist only in patterns:

| Form              | Matches                                              |
| ----------------- | ---------------------------------------------------- |
| `0..9`, `_..-1`   | a range, both ends included                          |
| `==name`          | a value equal to a name already bound or defined     |
| `name is pattern` | what the pattern does, and binds the whole value too |

`==name` compares a part. It cannot be the whole pattern after `is` or in an
arm, or stand in an alternative.

A name in a pattern always binds. It is never compared with a definition
of that name. A list pattern has one `*`. Alternatives, `A(n) | B(n)`, bind
the same names.

Write a pattern that always matches as a binding, with the pattern first:
`(x, y) = point`. Write one that can fail as a test, with the value first:
`lookup(key) is Ok(v) else return 0`.

The pattern of a binding or of a lambda's parameter must match every value. The
compiler checks this as it checks that arms [cover](#coverage) theirs. A name
matches every value, and so do `(x, y)` and the only constructor of a type.
Alternatives can match every value together:

```ruby
Shape : [Circle(Nat), Square(Nat)]

size : Shape -> Nat
size(shape) -> (
  (Circle(n) | Square(n)) = shape
  n
)

expect [Circle(1), Square(2)].map(|(Circle(n) | Square(n))| n) == [1, 2]
```

If you add a tag to `Shape`, both patterns become errors that name the tag. In a
lambda's parameter alternatives need parentheses, since `|` ends the parameters.

## Conditions

A choice between conditions has the same form as a value, as a clause's guards
and as an arm's:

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
names that both sides bind are in scope. Alternatives take parentheses,
`x is (A | B)`.

It is an error to use a name whose test might have failed, even where a
definition has that name. So in `r is Ok(limit) | limit > 8` the second `limit`
is an error, and does not mean a constant called `limit`. The rule is the same
for a test on either side of `|`, after `!` or in an argument. It holds to the
end of the line or branch. For a test in a condition, it holds for everything
that the condition decides: the `then`, the `else` and the lines below a line
that leaves.

A test along the `&`s of a condition is different. In the `else`, the test has
failed or was not needed, so the name means the definition again. It also does
after the `if`.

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

An early return is a line of its own, or an arm's whole result:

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

- `condition else return value` continues where the condition is true,
  with its names: `r is Ok(v) else return 0`.
- `if condition return value` leaves where the condition is true.
- `expr?` leaves with an `Error`, and otherwise its value is what the `Ok`
  contains. Alone on a line, `checked(order)?` continues where that is `{}`.

They return from the clause, the lambda, the value definition or the `expect`,
and not only from the block. A `return` cannot hide inside an expression. A
block, a branch or an arm may have one where its value is a body's, a line's, a
binding's or a `return`'s, and may not where it is an operand, an argument, an
element, a condition or a guard. So `1 + ( … )` always adds.

## Binding again

`x = f(x)` gives a name its next value, in its own block. Anything else needs
a new name. So a name stands for one thing, which changes a step at a time,
and the earlier value is out of reach after each step:

```ruby ignore
order = order.append(node)      # the next value of `order`
(seed, n) = random(seed)        # `seed` steps on, `n` is new
count = users.size()            # an error if `count` is bound: not a step
r is Ok(n) & m is Ok(==n)       # `==n` compares with the `n` before it
```

- On the right of `=`, the name still has its earlier value. The type may change.
- A name's own block is the one whose line binds it. A parameter's is its
  body, and what a test binds belongs to the block where it holds. A block
  inside cannot change what is outside it, so bind the value that it returns:
  `total = if c then total + x else total`.
- A pattern or a parameter never binds a name that is bound around it. It
  may have the name of a definition. Scopes side by side may share one: two
  arms, two lambdas or two clauses.
- The compiler warns about a binding or a parameter that nothing reads, which also
  catches a misspelled one. A name in a test or in a lambda's parameters may go
  unread.

## Coverage

Clauses and arms must cover every value, and the error shows one that is
missed. It is also an error if the unguarded clauses or arms above one leave it
no values to match.

- A clause or an arm with a guard counts as covering nothing, and so does a
  range, a string or `==name`. Add an `else` or a last `_`.
- The numbers and ranges above a clause are taken together. `5` or `3..7` below
  `0..9` cannot run, and neither can `3..7` below `0..4` and `5..9`, or `3`
  below `Succ(n)`. A clause that is needed to cover its values is accepted
  even if a range above it already matches them. So is a repeated `==name` or
  alternative.
- A tag row destructured with no catch-all is closed, so a caller cannot
  pass a tag that no pattern matches.
- A case with no values does not have to be covered: `Ok(v) = r` is a binding
  where `r` is a `Result(a, [])`.

## Why?

- **Why must matches be exhaustive?** Otherwise a program would need a trap for
  the values that no pattern matches. When a constructor is added later, the
  compiler also reports every match that ignores it.
- **Why `is`, and no `match`?** The same operator tests one pattern or chooses
  among several arms, so the language needs only one word. The value comes first
  because `expr is P` can fail and `P = expr` cannot.
- **Why may a binding have alternatives?** They were an error at first, and
  a binding accepted a constructor only if its type had no other. That was a
  second rule for which patterns match every value, stricter than the one for
  arms.
- **Why does `==name` compare, and not a repeated name?** A repeated name
  compared at first, and was easy to miss among many parameters.
- **Why is `x = f(x)` not mutation?** It creates a new value. A lambda or a
  record that contains the earlier one keeps it, and code outside the block does
  not see the step.
- **Why not forbid binding again altogether?** It was tried twice. Each step
  then needs a name, and every earlier value stays in reach under its own,
  where using it by mistake nearly always compiles.
- **Why are the other forms errors?** `count = users.size()` gives one name two
  meanings, `r is Ok(limit)` looks like a comparison with the `limit` in scope,
  and a step inside a lambda looks like a running total and is lost. With these
  rules, a line and its block are enough to tell whether it may bind a name,
  whatever comes after.
- **Why `->` before a body, and not `=`?** `=` was tried on the whole
  library. The two halves of a line blended, and a function's head looked
  like a binding.
- **Why not accept `list.get(2)` as certain where the compiler proves it?**
  A change in the optimizer could then stop a program compiling.
- **Why parentheses around a block?** They show the parser where the block ends,
  so it needs no rule about indentation. Braces are records.

## Open questions

- Should `expect` work in a body, for an assumption checked in development?
