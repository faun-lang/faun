# Functions, methods and operators

## Definitions

A definition is an optional signature and one or more clauses, tried in
order:

```ruby
size : List(a) -> Nat
size([]) -> 0
size([_, *rest]) -> 1 + size(rest)

expect size(["a", "b"]) == 2
```

- Write a definition in one place: the signature, then the clauses,
  with nothing but comments between them. Its `expect` lines come after the
  last clause. The same holds in a type's block.
- A call passes every argument. There is no currying, and there are no
  default, named or variadic arguments. Pass a record instead:
  `columns({indent: 4, *plain})`.
- A definition with no parameters is a value, `limit = 100`, used
  without parentheses. `limit()` is an error.

## Lambdas and callbacks

- A lambda, `|x| x + 1`, is always a whole argument of a call. If you would
  write the same one twice, define a function at the top level and pass it the
  values that the lambda would read.
- A section, `.name` or `.trim().size()`, is a lambda that reads its
  argument: `xs.map(.size())`. It stops before an operator, so a
  comparison needs the full form, `|x| x.cost >= 5`. In an update such as
  `{ticks: .add(1), *m}`, a section reads the [field's old value](data.md#records).
- You can pass a function to a call, but you cannot store it or return it.
- `?` in a lambda returns from the lambda.
- An effectful callback has a `=>` type ([effects](effects.md#effects)).

### Why are functions never stored?

The compiler then knows which function every call runs. A function taking a
callback is compiled once for each callback, so calling a parameter is a direct
call that the optimizer can read, and no closure exists. Every value is also
plain data, which is why every value can be compared, printed and hashed. Faun
tried closures first.

The cost is a copy for each callback. A table of handlers also has to be
written as data with a method that runs it:

```ruby
Op : [Double, Add(Nat)].(
  run : (Op, Nat) -> Nat
  run(Double, n) -> n * 2
  run(Add(k), n) -> n + k
)

expect [Double, Add(3), Double].fold(1, |n, op| op.run(n)) == 10
```

A recursion that wraps its callback again in each call would need endless
copies, and is rejected. Use data there too.

A lambda bound to a name, `scaled = |v| v * k`, was tried as well, copied to
each use. It could not be stored, call itself or run an effect. A function at
the top level can do the last two.

## Methods

A type's functions are in a block on its declaration, `T : … .( … )`.

- `x.m(a)` calls the `m` in the block of `x`'s type, with `x` first. The
  compiler chooses it from the type alone. No import is needed.
- Outside the block, call the same function as `T.m(x, a)`, and read a value as
  `T.zero`. Inside the block, use their names alone.
- A type has one block. Nothing can add a method from elsewhere, so you can find
  what `x.m()` means in one place. To add an operation to another's type,
  write a function or wrap the type.
- `p.count` reads a field and `p.count()` calls a method. The two may
  share a name, so a getter is `count(c) -> c.count`. Letting `p.count` call
  a method was tried, and made that getter call itself.
- A method is visible wherever its type's values are. For a private helper,
  write a top-level definition and don't export it.

### Derived members

If a signature in a type's block has no clauses, the compiler writes the member:

```ruby
Suit : [Clubs, Hearts, Spades].(
  compare : (Suit, Suit) -> Order
  inspect : Suit -> Str
)

expect Clubs < Spades & "${Hearts}" == "Hearts"
```

Only four members can be derived, each with this signature for a type `T`.
What the type contains must have the member. A type with parameters says so:
`equals : (Tree(a), Tree(a)) -> Bool where Equatable(a)`.

```ruby ignore
equals : (T, T) -> Bool
compare : (T, T) -> Order
inspect : T -> Str
hash_into : (T, h) -> h where Hasher(h)
```

A sum is ordered by its constructors as declared, then by their fields.

- A type with `compare` gets its `equals` from it, and may not declare both, so
  the two cannot disagree.
- A declared type has none of the four until you ask for them, because its
  meaning may differ from its shape. For example, 2/4 equals 1/2.

## Operators

An operator is a method of its left operand:

| Operator            | Method                                    |
| ------------------- | ----------------------------------------- |
| `+` `-` `*` `/` `%` | `add` `sub` `mul` `div` `mod`             |
| `-x` `!x`           | `neg` `not`                               |
| `==` `!=`           | `equals`                                  |
| `<` `<=` `>` `>=`   | `compare`, which returns `Lt`, `Eq`, `Gt` |
| `&` `\|` `^`        | `and` `or` `xor`                          |
| `<<` `>>`           | `shift_left` `shift_right`                |

Two operators do a little more. `&` and `|` on `Bool`
[skip their right side](computation.md#skipping-the-right-side), and pass names bound by
a [test](patterns.md#tests). `|` is also "the first that succeeded" on
`Result`, `parse(a) | parse(b)`, and "then by" on `Order`.

Give an operator one obvious meaning. Follow the laws its symbol
suggests. The compiler does not check them.

Both operands must have the same type, except in bit shifts.
In `word << count` and `word >> count`, `count` can be a `Nat` even
when `word` is a `U32`.

Comparisons return a `Bool`. For other operators, the method decides
the result type. Multiplying two lengths can give an area.

```ruby
Area : [Area(Nat)].(
  equals : (Area, Area) -> Bool
)

Length : [Length(Nat)].(
  mul : (Length, Length) -> Area
  mul(Length(x), Length(y)) -> Area(x * y)
)

expect Length(3) * Length(4) == Area(12)
```

A named call such as `x.mul(y)` takes the types in the method's signature.
Prefer a descriptive name for different types, as in `duration.scale(4)`.

Each type has only one `sub`. For a timestamp, subtraction could mean
measuring elapsed time or moving back by a duration. Use
`later.since(earlier)` to measure the difference and `later.shift(-delay)`
to move back.

### Precedence

From loosest to tightest: `|` and `^`, `&`, `is`, the comparisons, the shifts,
`+` and `-`, then `*`, `/` and `%`, the prefixes, and calls. Pairs that
programmers remember differently have no order and need parentheses:

- `^` beside `&` or `|`;
- a shift beside arithmetic, `&`, `|`, `^` or a shift: `(hi << 8) | lo`;
- a comparison of a comparison, `a == b == c`;
- an `is`, its arms included, before a tighter operator or another `is`:
  `(size is (Small then 1 Large then 2)) + 1`.

`x == 3 & y == 5` needs no parentheses, but a mask does: `(b & mask) == mask`.
If you leave them out, the type error tells you to add them. With Rust's order,
masks would need none, but conditions would, and those are far more common.

A program cannot define operators or change their order.
