# Numbers

This note owns Faun's integers: how a numeral gets its type, the
arbitrary-precision `Nat` and `Int`, the fixed-width words `U8`, `U16`, `U32`
and `U64`, and what arithmetic returns at its edges: subtraction below
zero, division by zero and the sign of a remainder. Floats have their own
note.

## Numerals

Context decides whether an integer literal is a `Nat`, `Int`, `U8`, `U16`,
`U32` or `U64`. With no other context it is a `Nat`, or an `Int` if negated.
Hexadecimal and binary literals write the same values in other bases. A
character literal is its Unicode scalar value, and at `U8` only ASCII is
allowed ([strings](strings.md)).

```ruby
double(x) -> x.mul(2)

byte : U8
byte = 200

expect double(21) == 42
expect double(byte) == 144
expect 0xff == 255 & 0b1101 == 13 & ')' == 41
```

The `2` in `double` takes the same type as `x`. The function works for
the integer types above, not for every type with `mul`. A custom type does
not gain literal syntax by defining a conversion from `Nat`. Call the
conversion explicitly.

In an unsigned definition, a numeral's type may be constrained only by the
members the definition calls. Each use of the definition then decides it.
The numeral has the one type of the list above that those members allow, or
the default if they allow several:

```ruby
weigh(items) -> items.map(|_| 200).sum()

small : List(Str) -> U8
small(items) -> weigh(items)

expect weigh(["a", "b"]) == 400
expect small(["a", "b"]) == 144
```

The default applies after everything that can decide the type: the
arguments, the result, the called members and their bounds. All undecided
numerals take their defaults together, so the order of a definition's calls
does not matter. If a member then does not fit, the definition needs a
signature. So does one with any other type that nothing decides, such as
the elements of an empty list.

A numeral at an `Int` or a word is shorthand for what the type's `from_nat`
returns for the number written, evaluated at compile time. `from_nat`
returns `Err` for `300` at a `U8`, so `300` written where a `U8` is expected
is rejected, as a pattern or an expression:

```
error: `300` is out of range for `U8`
  = note: `U8.from_nat(300)` is `Err(TooBig)`
```

Nothing else says which numbers a word accepts: no bound is declared beside
the type. `-1` at a word is rejected too. The error is about what is
written, not what is computed: `U8.wrap(300)` is `44`. `Nat` and `Int`
accept a numeral of any size.

A numeral with a point, `1.5`, belongs to the floats, and a numeral without
one never does ([floats](floats.md)). A numeral in a pattern is an equality
test ([pattern matching](../forms/pattern-matching.md)).

## `Nat` and `Int`

Both are ordinary types in the standard library, with arithmetic written as
clauses over their constructors:

```ruby ignore
Nat : [Zero, Succ(Nat)].(
  sub : (Nat, Nat) -> Nat
  sub(0, _) -> 0
  sub(m, 0) -> m
  sub(Succ(m), Succ(n)) -> m - n
)

Int : [Pos(Nat), NegSucc(Nat)]
```

(Excerpts from `nat.fn` and `int.fn`.) `NegSucc(n)` is `-(n + 1)`, so zero
is only `Pos(0)` and every integer has one representation. A program writes
numerals, and imports a constructor from `std` where it needs one
([why](../forms/modules.md#why-does-the-prelude-leave-out-the-constructors-of-numbers-and-lists)):

```ruby
import std {Succ}

half : Nat -> Nat
half(Succ(Succ(n))) -> half(n) + 1
half(_) -> 0

expect half(7) == 3
```

`Int.abs` returns a `Nat`, and `Nat.from_int` returns `Err(Negative)` for a
negative integer. There is no `Int.gcd`: the divisor of two integers is
`Nat.gcd(a.abs(), b.abs())`, a natural whatever the signs.

`Nat`, `Int` and the words define `+`, `-`, `*`, `/` and `%`, and a `cmp`
that `<`, `==` and the other comparisons read
([operators](../forms/operators.md)). At the edges:

| Expression             | Result          | Rule                             |
| ---------------------- | --------------- | -------------------------------- |
| `3 - 5`                | `0`             | natural subtraction is monus     |
| `3.checked_sub(5)`     | `Err(Negative)` | the checked form                 |
| `7 / 0`, `7 % 0`       | `0`, `7`        | the same for every type          |
| `-7 / 3`, `-7 % 3`     | `-3`, `2`       | Euclidean: no negative remainder |
| `7 / -3`, `7 % -3`     | `-2`, `1`       | the divisor's sign is not kept   |
| `U8.of_nat(3) - 5`     | `254`           | the words are rings              |
| `U8.of_nat(255) * 255` | `1`             |                                  |

`a = (a / b) * b + a % b` holds for every `a` and `b` of every type, zero
included.

## How a `Nat` runs

The clauses specify the operations and are not how they run. Barb
recognizes a definition by the shape of its equations, never by its name,
and compiles a call of it as one operation: addition, monus,
multiplication, division, remainder, comparison, power and the bitwise
walks ([Barb](../machine/barb.md)). A program's own counting type is
recognized the same way:

```ruby
Tally : [Empty, Mark(Tally)].(
  plus : (Tally, Tally) -> Tally
  plus(Empty, y) -> y
  plus(Mark(x), y) -> Mark(plus(x, y))

  times : (Tally, Tally) -> Tally
  times(Empty, _) -> Empty
  times(Mark(x), y) -> plus(y, times(x, y))
)
```

`faun emit barb` shows `plus` as `<add>` and `times` as `<mul>`.

A modular power is written `base.pow(exponent) % modulus`. The compiler
reduces after each multiplication and does not build the full power. A
zero modulus leaves the power unreduced, and a modulus of one gives zero
even at exponent zero:

```ruby
expect 3.pow(200) % 1000 == 1
expect 3.pow(4) % 0 == 81
expect 5.pow(0) % 1 == 0
```

A small natural is stored in one machine word with no allocation, and a
larger one is a reference-counted object of digits. Where range analysis
proves a bound, the value is a plain word with no tag test
([ranges](../machine/ranges.md)). When memory for naturals runs out, the
program ends with status 2.

## The words

`U8`, `U16`, `U32` and `U64` are `Nat` behind a private constructor, and
every operation reduces its result modulo `2^k`:

```ruby ignore
U8 : Nat.(
  add : (U8, U8) -> U8
  add(U8(a), U8(b)) -> U8((a + b) % 256)

  sub : (U8, U8) -> U8
  sub(U8(a), U8(b)) -> U8((a + 256 - b) % 256)
)
```

(Excerpt from `u8.fn`.) Division, remainder and the order use the unsigned
representatives, with the same zero rules. The words have `&`, `|`, `^`,
`!`, the shifts `<<` and `>>`, `rotate_left` and `rotate_right`. A shift by
the width or more is zero. They count bits as Rust's integers do, with
`count_ones`, `trailing_zeros` and `leading_zeros`. `Int` has no bitwise
operations.

`wrap` keeps the destination's low bits, whether the input is a `Nat` or
another word: `U8.wrap(300)` is 44. `from_nat` is for a value that must
fit: `U8.from_nat(300)` returns `Err(TooBig)`. Exact widening, such as
`U64.of_u8`, cannot wrap. On a word, `of_nat` wraps.

Word arithmetic compiles to machine arithmetic: a `U64` product is one
multiplication.

## Rationale

### Why does a numeral take its type from context?

One spelling then serves every integer type, with no suffixes like Rust's
`3u8` and no casts, and generic code such as `double` above needs nothing
more. The list of types is closed so that a numeral always means an exact
integer: each type on it either represents the written value or rejects it
at compile time. Haskell lets any `Num` instance take a literal through
`fromInteger`, so `300 :: Word8` is `44`, with at most a warning.

The cost is that a type of your own takes no numeral. You write
`Money.of_nat(7)`, a conversion the reader can see.

### Why is `Nat` arbitrary-precision rather than a machine word?

Overflow is a silent wrong result, and Faun has no trap to turn it into an
error. A fixed-width `Nat` would have to wrap, which is what the words
already do, so `Nat` keeps the other meaning: a count is the count. C's
32-bit `int` version of spectral-norm's matrix entry overflows past about
`n = 23,000`. Faun's `Nat` version neither wraps nor needs a declaration.

It stays fast because most numbers are small. Small naturals are stored in
the word, and range analysis removes the tag test where it can prove a
bound. Recognizing operations by shape and not by name keeps the library
the specification and gives a user's own types the same speed. A near miss
is safe: the definition runs as written.

The cost is paid where nothing bounds a value: each operation tests the
tag. A walk that matches no recognized shape also runs as written, one step
for each unit. Where a value has a known width, a word is the recourse:
n-body stores its step count in a `U32`, as C stores it in an `int`, so the
loop counts in a machine word.

### Why is natural subtraction monus?

A `Nat` has no negatives, and `sub` must return a `Nat` for every pair, so
it stops at zero. Monus is what the clauses say: remove one from each until
either is zero. The standard library relies on it. `Str.pad_end(text,
width)` appends `" ".repeat(width - scalars(text))`, and text that is
already wider gets no spaces, with no comparison written.

The alternatives cost more. Returning an `Int` would change the type of
every countdown, and returning a `Result` would put a `?` on every
subtraction. The cost of monus is that a mistaken `a - b` with `b > a`
returns 0 silently. Where that would be a mistake, `checked_sub` reports
it, and where the sign matters, use `Int`:

```ruby
withdraw : (Nat, Nat) -> Result(Nat, [Negative])
withdraw(balance, amount) -> balance.checked_sub(amount)

expect withdraw(5, 3) == Ok(2)
expect withdraw(3, 5) == Err(Negative)
expect Int.of_nat(3) - 5 == -2
```

### Why are the words rings that wrap?

The programs that use fixed widths need modular arithmetic. Hashes,
checksums, random generators and ciphers are written in it. `md5.fn` adds
four `U32`s and rotates in one line, and the standard library's hasher
multiplies a `U64` by a prime.

Wrapping is the definition, not a failure, so there is nothing to detect,
and every word has an additive inverse: `U8.of_nat(0) - 1` is `255`. Rust
traps on overflow in debug builds and wraps in release builds, so the same
program means two things. A `U8` means one thing everywhere.

The cost is that a word is not a small `Nat`, and the two are not
interchangeable. `from_nat` is the checked narrowing, both for a written
numeral at compile time and for a computed value at run time.

### Why does division by zero return zero, and `a % 0` return `a`?

Faun has no panic, so every arithmetic operation must return a value.
Zero is the quotient that keeps `a = (a / b) * b + a % b` true at `b = 0`,
provided `a % 0` is `a`. Lean's natural division does the same. A division
that cannot fail also leaves the optimizer free to drop one that nothing
reads, or to move it. A division that could trap would be an effect, fixed
in place ([computation](../computation.md)).

The cost is that a zero divisor gives a plausible result and not an error,
so test the divisor where zero means a mistake. Earlier designs tried the
other options. One trapped and offered checked variants, which gave pure
code a way to crash. Another returned `a % 0 = 0`, which breaks the
identity.

### Why Euclidean signed division?

The remainder is then never negative: `0 <= a % b < |b|` for any nonzero
`b` of either sign. So `%` is usable as an index or a position on a dial:
`-5 % 100` is `95`, not `-5`. The identity still holds.

The cost is surprise for anyone from C, Rust or Java, whose `/` truncates.
`-7 / 2` is `-4` here and `-3` there. Python floors, which agrees for a
positive divisor but not a negative one: `7 % -3` is `-2` in Python and `1`
in Faun. Rust's `div_euclid` and `rem_euclid` give Faun's results.

## Related

- [Floats](floats.md): the numerals with a point, and conversions from
  integers
- [Strings](strings.md): character literals in byte positions, and
  `to_str`
- [Operators](../forms/operators.md): `+`, `%`, `&` and `<` as methods
- [Pattern matching](../forms/pattern-matching.md): numerals and ranges as
  tests
- [Types](../types.md): inference, and the `where` bounds generic
  arithmetic uses
- [Memory](../machine/memory.md): the reference counting large naturals
  share with every other cell
