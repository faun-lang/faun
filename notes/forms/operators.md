# Operators

This note owns Faun's operators: each one as a call of a named method on
its left operand, the four orderings read from one `cmp`, `&`, `|`, `^` and
`!` on `Bool` and on bits, the shifts, the right side that `&` and `|` skip
on `Bool`, and precedence. The members behind `==` and `<` are owned by
[methods](methods.md), and `is` by [pattern matching](pattern-matching.md).

## Operators are methods

Every operator is a method of its left operand's type, found as a dot call
is:

| Written              | Calls                                 |
| -------------------- | ------------------------------------- |
| `a + b`, `a - b`     | `a.add(b)`, `a.sub(b)`                |
| `a * b`, `a / b`     | `a.mul(b)`, `a.div(b)`                |
| `a % b`              | `a.mod(b)`                            |
| `a == b`, `a != b`   | `a.equals(b)`, and its `not`          |
| `a < b` and the rest | `a.cmp(b)`, read as below             |
| `a & b`, `a \| b`    | `a.and(b)`, `a.or(b)`                 |
| `a ^ b`              | `a.xor(b)`                            |
| `a << b`, `a >> b`   | `a.shift_left(b)`, `a.shift_right(b)` |
| `-a`, `!a`           | `a.neg()`, `a.not()`                  |

A type gets an operator by having the method, and generic code requires it
by a `where` bound on the same member:

```ruby
Money : [Cents(Int)].(
  add : (Money, Money) -> Money
  add(Cents(a), Cents(b)) -> Cents(a + b)

  neg : Money -> Money
  neg(Cents(a)) -> Cents(-a)

  cmp : (Money, Money) -> Order
  cmp(Cents(a), Cents(b)) -> a.cmp(b)
)

total : List(a) -> a where a.zero : a, a.add : (a, a) -> a
total(xs) -> xs.fold(a.zero, |sum, x| sum + x)

expect Cents(5) + Cents(7) == Cents(12)
expect -Cents(5) < Cents(0)
expect total([1, 2, 3]) == 6
```

There is no operator declaration: the set of operators and their precedence
are fixed. Rotations, powers and conversions are named, `rotate_right`,
`2.pow(n)`, `U64.of_nat(n)`. What `/` and `%` return, by zero among other
cases, is owned by [numbers](../values/numbers.md).

## Orderings

A type is ordered by one `cmp : (T, T) -> Order`, where `Order` is `[Lt,
Eq, Gt]`. `<` is true where `cmp` returns `Lt`, `<=` where it returns `Lt`
or `Eq`, and `>` and `>=` likewise. No type defines `<` itself, and a type
with no `cmp` has none.

## `&`, `|`, `^` and `!`

`&`, `|` and `^` are `and`, `or` and `xor`: logical on `Bool`, bitwise on
`Nat` and the words. `!` is `not`. `Int` has no bitwise operations.

`|` is also the first value that did not give up. On `Order` it is the
first that is not `Eq`, so `a.x.cmp(b.x) | a.y.cmp(b.y)` orders by `x` and
then `y`. On `Result` it is the first that is `Ok`, so `parse(a) |
parse(b)` tries each in turn.

### On `Bool`, the right side waits

On `Bool`, `&` and `|` evaluate their right side only where the left has
not decided the result. This is promised:

```ruby
odd : Nat -> Bool
odd(n) -> n != 0 & !odd(n - 1)
```

The method call `a.or(b)` is not the operator. It is an ordinary call, and
evaluates both arguments first.

Because the right side may not run:

- `?` on the right of `&` or `|` is rejected, since it would return early
  from a side that may not be evaluated.
- A `!` call there is rejected, since a skipped effect would be silent
  ([effects](effects.md)).
- A name that a test on the left binds is in scope on the right of `&`:
  `r is Ok(v) & v < 100`.
- A `File` that a test there destructures counts as consumed on one branch
  and kept on the other, and is rejected.

For any other type an operator's right side is an argument like any other.

## Shifts

`<<` and `>>` are `shift_left` and `shift_right`, on `Nat` and the unsigned
words. The count is a `Nat` whatever the word: `b << 3`, or `b <<
n.to_nat()` for a word count. `>>` brings in zeros from the top. A word
shifted by its width or more is zero, and a `Nat` has no width and grows,
`1 << 100`.

## What an operator should mean

An operator is a method, and a method may take and return any types, so the
language requires nothing more: `price * 3` may call `mul : (Money, Int) ->
Money`. A reader expects more of a symbol, and a type's operators follow
these conventions:

- **One obvious meaning.** Define an operator only where it has one meaning
  nobody would mistake, and name anything less certain. Where two
  subtractions are both natural, the difference of two instants and an
  instant moved back by a duration, neither is `-`: they are
  `later.since(earlier)` and `instant.minus(duration)`.
- **Closed, by default.** `+`, `-`, `*`, `/`, `%`, `&`, `|` and `^` take
  two of a type and return that type. A fallback that returns a different
  type is a method, `ok_or`, not `|`.
- **The most natural partner, where not closed.** A quantity is scaled by a
  plain number, `Money * Nat -> Money`, since `Money * Money` means nothing.
  An offset moves a point, `Instant + Duration -> Instant`.
- **The laws its symbol suggests.** `+` and `*` associate, `+` commutes,
  and `a == b` is true exactly where `a.cmp(b)` is `Eq`. None is checked.
  An `expect`, or a property test, is how a type shows that it keeps them.

## Precedence

Loosest first. Each level is left-associative, except the shifts:

| Level | Operators                                          |
| ----- | -------------------------------------------------- |
| 1     | `\|`, and `^` (beside `&` or `\|`, parenthesized)  |
| 2     | `&`                                                |
| 3     | `is`                                               |
| 4     | `==`, `!=`, `<`, `<=`, `>`, `>=`                   |
| 5     | `<<`, `>>` (beside 1, 2, 5, 6 or 7, parenthesized) |
| 6     | `+`, `-`                                           |
| 7     | `*`, `/`, `%`                                      |
| 8     | prefix `-` and `!`                                 |
| 9     | calls, `.member`, `?`                              |

- **A condition needs no parentheses and a mask does.** `x == 3 & y == 5`
  reads as written. `(b & mask) == mask` needs its parentheses: without
  them it is `b & (mask == mask)`, a type error whose help gives the
  parenthesized form.
- **`^` has no order with `&` or `|`.** `a ^ b & c` is rejected, and the
  help offers both groupings. `^` chains with itself, and against
  everything else it is at `|`'s level.
- **A shift is ordered only against comparisons and what binds tighter.**
  `x << 3 == y` is `(x << 3) == y`. Beside arithmetic, `&`, `|`, `^` or
  another shift it is rejected: `(op >> 5) & mask`, `(hi << 8) | lo`.
- **A prefix takes the whole call after it:** `-x.abs()` is `-(x.abs())`.
- **A test is not tested again or compared:** `x is A is B` and `x is 3 ==
  y` are rejected.

A line that begins with an infix operator continues the line before it, so
a long condition may break before its `&`.

## Rationale

### Why are operators method calls?

So that an operator means one definition that a reader can find. `a + b` is
the `add` in the block of `a`'s type and nothing else: no overload set, no
operator declaration, and no instance to register. A type gains `+` by
defining `add`, and a generic definition requires `+` by the same `where`
bound it would write for a call of `add`.

The cost is a fixed table to learn, and no symbol for an operation the
table lacks, such as a dot product. That is a named method.

### Why do the four orderings come from one `cmp`?

An order is one fact. Four functions returning `Bool` are four views of it
that nothing stops from disagreeing, with `a < b` and `a > b` both true.
Reading all four from one `Order` makes that unwritable. A type writes one
definition, generic code requires one bound, and a sort or a merge that
needs all three outcomes calls once.

The cost is that `Order` is a total order. A partial order, such as sets
under inclusion, has no `cmp` and so no `<`, and uses named methods. One
`cmp` also does not make an order lawful: that it is transitive is still
the author's to get right.

### Why does one `&` serve logic and bits?

On `Bool`, logical and is bitwise and on a single bit, so the two are one
operation. A type has one `and` method, so one symbol is enough, and `&&`
and `||` would be second spellings of the same call. The word operators
`and` and `or`, which would leave `|` to patterns, were rejected: every
`Bool` expression would change.

### Why this precedence?

Every grouping the language makes for the reader should be one that most
programmers already make. Where programmers disagree, the language should
require parentheses and not guess. Against that, a line should not be so
full of parentheses that it stops reading as the condition it is.

So the order can be derived: arithmetic as at school, then compare, then
combine, and "and" before "or" as in Boolean algebra. `^` and the shifts
have no place among the combining operators and arithmetic, and the
compiler says so when it matters. This is the rule of Carbon's
[precedence proposal](https://docs.carbon-lang.dev/proposals/p000555-operator-precedence.html):
order a pair only where most developers would remember the order, since a
rule can be added later and not easily removed.

What other languages do:

| Language    | Bits vs `==` | `&` vs `\|` | `^`       | Shifts    |
| ----------- | ------------ | ----------- | --------- | --------- |
| C, Java, JS | looser       | `&` first   | between   | under `+` |
| Rust        | tighter      | `&` first   | between   | under `+` |
| Go          | tighter      | `&` first   | with `\|` | with `*`  |
| Python      | tighter      | `&` first   | between   | under `+` |
| Swift       | tighter      | `&` first   | with `\|` | over `*`  |
| Gleam, Roc  | none         |             |           | named     |
| Carbon      | ordered      | rejected    | rejected  | unordered |
| Pony, Pyret | none         | rejected    | rejected  | rejected  |

They agree that `&` binds before `|` and that a shift binds tighter than a
comparison. They disagree about `^` and about shifts against arithmetic.
Faun orders what they agree on and rejects what they do not.

### What else was considered?

When the order of `&`, `|` and `^` was decided, about 450 lines of Faun
joined comparisons with `&` or `|`, about 75 used `&`, `|` or `^` on bits,
17 mixed `&` with `|`, and none mixed `^` with either.

- **C's order.** Bits looser than comparisons, `&` before `^` before `|`.
  Nobody remembers where `^` goes.
- **`&` and `|` for `Bool` only, bits as named methods,** as in Gleam and
  Roc. It removes the mask trap. `&` would stop being sugar for `.and()` on
  every type, an exception to a rule that has none.
- **A separate spelling for logic,** `&&` and `||` or `and` and `or`, with
  the bit operators tighter than comparisons. Masks read naturally. It is a
  second spelling of one method, and every condition would be rewritten.
- **Every mix parenthesized,** as in Pony and Pyret. One rule with no
  table. `i * 4 + 3 < len` would become `((i * 4) + 3) < len`, noise for
  groupings nobody misreads.
- **`&`, `|` and `^` unordered against comparisons.** The mask trap could
  not be written. One `&` means both logic and bits, and the parser cannot
  tell which before types are known, so every joined condition would need
  parentheses, `(x == 3) & (y == 5)`, on about 270 lines.
- **`&`, `|` and `^` unordered among themselves,** as in Carbon. It was
  built first, then relaxed. And-before-or is the one ordering among the
  three that languages agree on, and a line such as MD5's `b & c | !b & d`
  reads naturally.

### What does the precedence risk?

It leaves three groupings to the reader that a stricter rule would reject:

- **And and or mixed in a condition.** `x == 0 | y == 1 & z == 2` is `x ==
  0 | (y == 1 & z == 2)`. GCC warns about this mix, because someone
  sometimes means the other. Faun chose quiet lines over that warning.
- **A comparison of Booleans beside `&`, `|` or `^`.** Where every operand
  is a `Bool`, `a & b == c` is `a & (b == c)` and type-checks.
- **A shift inside a comparison beside `&`, `|` or `^`.** `a & x << 3 == y`
  is `a & ((x << 3) == y)`. A reader from Go, whose `&` and `<<` share a
  level above `==`, reads it otherwise. On numbers it is a type error, and
  on `Bool` it type-checks.

A [linter](../lints.md) could flag them without the language rejecting
them.

### Why do `&`, `|` and `^` sit looser than comparisons?

Because conditions combine comparisons: `x == 3 & y == 5` and `n == 0 |
odd(n - 1)` need no parentheses. C puts its bitwise operators at the same
place, and the cost is C's: a mask test needs parentheses, `(b & mask) ==
mask`. In C the unparenthesized form compiles and does the wrong thing. In
Faun it passes a `Nat` and a `Bool` to one `and`, which is a type error that
says what the precedence is and what to write:

```text
error: mismatched types
 --> flate.fn:3:30
  |
3 | compressed(flags) -> flags & 4 == 0
  |                      -----   ^^^^^^ expected `Nat`, found `Bool`
  |                      |
  |                      expected because this is `Nat`
  |
  = note: `&` binds looser than `==`
  = help: group the `&`: `(flags & 4) == 0`
```

The alternative is Rust's: the bit operators above comparison. A mask test
would need no parentheses, but `a == 1 & b == 2` would read `(a == (1 & b))
== 2`, so every condition that joins comparisons would need them, and
conditions are written far more often than masks. Splitting the symbol,
`&&` loose and `&` tight, would solve both with a second spelling of one
method.

### Why has `^` no order with `&` and `|`?

Because languages disagree on it. C, Rust and Python put `^` between `&`
and `|`, and Go puts it at `|`'s level. So `a | b ^ c` is `a | (b ^ c)` to a
reader from C and `(a | b) ^ c` to a reader from Go. Faun rejects it, and
the parentheses say which is meant.

The cost is parentheses where `^` meets `&` or `|`, as in a hash that masks
a mixture, `(a ^ b) & mask`. C's order once let one through unmasked
([compression](../compression.md)). `a ^ b ^ c` needs none, since `xor`
associates.

### Why are `<<` and `>>` operators, and why do they take parentheses?

Because bit-heavy code reads like the references it is written from. An
emulator decodes `(op >> 5) & 7` and joins `(hi << 8) | lo`, as the hardware
manual writes them, and `op.shift_right(5) & 7` makes the reader translate.
Two more symbols in a closed table cost little, and both spellings remain.

Where a shift binds, languages disagree. C and most others put shifts
looser than `+`, and Go at the multiplication level, so `1 << n - 1` is `1
<< (n - 1)` in C and `(1 << n) - 1` in Go. All agree that a shift binds
tighter than a comparison. So a shift is ordered only against comparisons,
and takes parentheses beside arithmetic, `&`, `|` or `^`, which
bit-twiddling code mostly writes anyway. `x << a << b` does not chain, as
in Carbon.

The count is a `Nat`: a count of places, never negative and with no width.
A count of a word type would need a rule for which word, and would have to
wrap or be rejected. A count that is a bounded `Nat` costs nothing at run
time, since range analysis keeps it a word.

Only `Nat` and the unsigned words shift, so `>>` is always a logical shift
and there is no `>>>`. `Int` has no bitwise operations, since a two's
complement bit pattern is not its value. A shift by the width or more is
zero, where C leaves it undefined and x86 shifts by the count modulo the
width.

The cost is parentheses in `x << 3 | y`, which C reads without them, and in
`1 << n - 1`. The error gives both groupings.

### Why do `&` and `|` on `Bool` skip their right side?

Conditions are written to rely on it. A recursion's base case is the left
side, `n == 0 | odd(n - 1)`, and a test on the left binds names that the
right side reads, `xs.first() is Ok(x) & x > 10`. Without the promise,
every such line would be an `if` or a guard. The cost is that `&` and `|`
on `Bool` are the one place an operator is not an ordinary call, which is
why `?` and a `!` call on their right are rejected.

### Why may an operator's operands differ in type?

Because an operator is a method, and a method's types are its author's to
choose. With a rule that `+` must be `(T, T) -> T`, scaling a quantity and
moving a point by an offset would need names for operations everyone writes
with a symbol. What makes overloading hard to read in other languages is
several definitions of one operator chosen by argument types. A Faun type
has one `mul`, found from the left operand alone. The conventions above are
not checked because they are judgements that a compiler cannot make.

The cost is that nothing stops an odd operator, and that `price * 3` does
not make `3 * price` work: that is `Int`'s `mul`, which takes no `Money`.
A lint for an operator that is neither closed nor a familiar pairing is an
open question.

### Why may no program define operators?

A program reads the same whatever it imports: the symbols, their meaning as
method names, and their precedence are fixed by the language. Haskell's and
Scala's user operators trade that away for libraries that read like their
domain. A named method says what it does.

## History

- **2026-11-20:** `^` lost its place between `|` and `&`, which was C's
  order. A build that also left `&` and `|` unordered was relaxed to keep
  `&` before `|`.
- **2026-11-21:** `<<` and `>>` became operators, where shifts had been
  named methods only.

## Related

- [Methods](methods.md): `equals` and `cmp`, derived or written, and why a
  type has at most one
- [Pattern matching](pattern-matching.md): `is`, and the names a test binds
  along `&`
- [Numbers](../values/numbers.md): arithmetic, words, and division by zero
- [Floats](../values/floats.md): a total `cmp`, and IEEE 754's comparisons
  by name
- [Lints](../lints.md): what a linter should flag and the compiler leaves
  alone
- [Pony: operator precedence](https://tutorial.ponylang.io/expressions/ops)
