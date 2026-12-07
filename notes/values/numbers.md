# Numbers

This note owns Faun's integers: how a numeral gets its type, the
arbitrary-precision `Nat` and `Int`, the fixed-width words `U8`, `U16`, `U32`
and `U64`, and what arithmetic returns at its edges, such as subtraction
below zero, division by zero and the sign of a remainder. Floats have their
own note.

## Numerals

Context decides whether an integer literal is a `Nat`, `Int`, `U8`, `U16`,
`U32` or `U64`. With no other context it is a `Nat`, or an `Int` if negated.
Hexadecimal and binary literals spell the same values in different bases.
A character literal gives its Unicode scalar value, and at `U8` only ASCII
is allowed ([strings](strings.md)).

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

In an unsigned definition a numeral's type may be mentioned by nothing but
the members the definition calls. Each use of the definition then decides
it. The numeral has the one type of the list above that those members allow,
or the default if they allow several:

```ruby
weigh(items) -> items.map(|_| 200).sum()

small : List(Str) -> U8
small(items) -> weigh(items)

expect weigh(["a", "b"]) == 400
expect small(["a", "b"]) == 144
```

The default comes after everything that can decide the type: the arguments,
the result, the called members and the bounds of those members. All
undecided numerals take their defaults together, so the order of a
definition's calls does not matter. If a member then does not fit, the
definition needs a signature. So does one with any other type that nothing
decides, such as the elements of an empty list.

A numeral is a `Nat`, and at an `Int` or a word it is shorthand for the
type's constructor from a natural: what its `from_nat` returns for the
number written, evaluated where the numeral is compiled. `200` at a `U8`
is the value `U8.from_nat(200)` returns `Ok` with, and `3` at an `Int` the
one `Int.from_nat(3)` does, which rejects nothing. `from_nat` returns `Err` for
`300`, so `300` written where a `U8` is wanted is rejected, as pattern or
expression, with the result in the note:

```
error: `300` is out of range for `U8`
  = note: `U8.from_nat(300)` is `Err(TooBig)`
```

Nothing else says which numbers a word takes: no bound is declared beside
the type, and the compiler calls nothing a program could not. `-1` is
rejected too, a word having no negative numerals. The error is of what is
written, not of what is computed: `U8.wrap(300)` is `44`, since wrapping
is what a `U8` means. `Nat` and `Int` take a numeral of any
size, so `0x10000000000000000` is `18446744073709551616`.

A numeral with a point, `1.5`, belongs to the floats, and a numeral without
one never does ([floats](floats.md)). A numeral in a pattern is a test of
equality ([pattern matching](../forms/pattern-matching.md)).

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
is only `Pos(0)` and every integer has one spelling. A program writes
numerals, and imports a constructor from `std` where it wants one
([why](../forms/modules.md#why-does-the-prelude-leave-out-the-constructors-of-numbers-and-lists)):

```ruby
import std {Succ}

half : Nat -> Nat
half(Succ(Succ(n))) -> half(n) + 1
half(_) -> 0

expect half(7) == 3
```

`Int.abs` returns a `Nat`; `Nat.from_int` returns `Err(Negative)` for a
negative one. `Nat.gcd` is the greatest common divisor, zero only for two
zeros, and there is no `Int.gcd`: two integers' is their magnitudes',
`Nat.gcd(a.abs(), b.abs())`, a natural whatever the signs.

```ruby
expect Nat.gcd(12, 18) == 6 & Nat.gcd(0, 7) == 7 & Nat.gcd(0, 0) == 0
expect Nat.gcd((-12).abs(), 18) == 6
```

`Nat`, `Int` and the words define `+`, `-`, `*`, `/` and `%`, and a `cmp`
that `<`, `==` and the rest are views of
([operators](../forms/operators.md)). At the edges:

| Expression             | Answer          | Rule                             |
| ---------------------- | --------------- | -------------------------------- |
| `3 - 5`                | `0`             | natural subtraction is monus     |
| `3.checked_sub(5)`     | `Err(Negative)` | the checked form                 |
| `7 / 0`, `7 % 0`       | `0`, `7`        | the same for every type          |
| `-7 / 3`, `-7 % 3`     | `-3`, `2`       | Euclidean: no negative remainder |
| `7 / -3`, `7 % -3`     | `-2`, `1`       | the divisor's sign is not kept   |
| `U8.of_nat(3) - 5`     | `254`           | the words are rings              |
| `U8.of_nat(255) * 255` | `1`             |                                  |

Each row is checked by `faun test`. `a = (a / b) * b + a % b` holds for
every `a` and `b` of every type, zero included.

## How a `Nat` runs

The clauses specify the operations; they are not how they run. Barb, the
compiler's optimizing tier ([Barb](../machine/barb.md)), recognizes a definition by
the shape of its equations, checked by induction, and returns a call of it
as the one operation it is: addition, monus, multiplication, division,
remainder, comparison, power, and the bitwise walks. It never reads a name.
A program's own counting type, spelled nothing like `Nat`, is recognized
the same way:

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

`faun emit barb` shows `plus` as `<add>` and `times` as `<mul>`, and a
product of two tallies of a million marks each is one multiplication.

For a modular power, write `base.pow(exponent) % modulus`. When a
recognized power is used only by the remainder in the same block, and is
not known to fit a word, machine lowering reduces after each multiplication
instead of constructing the full power. One that fits is worked out whole:
`2.pow(n) % 18446744073709551616` with `n < 64`, as `U64.shift_left` of one
comes to, is a shift. For a positive modulus the products before reduction are
smaller than the square of the modulus. A zero modulus still leaves the
power unreduced, and a modulus of one gives zero even at exponent zero.

```ruby
expect 3.pow(200) % 1000 == 1
expect 3.pow(4) % 0 == 81
expect 5.pow(0) % 1 == 0
```

Machine lowering then holds a natural in one word. A natural small enough
that twice it fits the word is held as twice itself, low bit clear, and
needs no allocation. A larger one is a reference-counted object of
word-sized digits, least significant first, which the runtime adds and
multiplies a word at a time and divides by Knuth's algorithm D. A sum of
two small numbers is the small sum, so the common case costs a test of the
tag. So does a quotient or a remainder by a word, and a natural read back
as a word. A remainder by a divisor no larger than half a word is below it
whatever it divides, so `i % 3 == 0` on a natural nothing bounds is a test
of the tag, a word's division and a comparison of words, with nothing to
release, as on a `U64`. Where range analysis proves a value below a bound, it is held as a
plain word with no test: in `spectralnorm` the row index, taken from
`List.range`, is a word, while the column, a counter nothing bounds, is a
natural ([spectral-norm](../spectralnorm-performance.md)). A loop's
natural gets its bound only from a guard, never from a guess at how far a
program counts: where a walk steps `bit` by nine while `bit + 9 <= total`,
the guard bounds `bit` by `total` less nine, and if `total` is bounded so
is `bit`. A natural no guard bounds stays the tagged word, whose sum
crosses into digits rather than wrap. Running out of
memory for naturals ends the program with status 2.

## The words

`U8`, `U16`, `U32` and `U64` are `Nat` behind a private constructor, and
every operation reduces its answer modulo `2^k`:

```ruby ignore
U8 : Nat.(
  add : (U8, U8) -> U8
  add(U8(a), U8(b)) -> U8((a + b) % 256)

  sub : (U8, U8) -> U8
  sub(U8(a), U8(b)) -> U8((a + 256 - b) % 256)
)
```

(Excerpt from `u8.fn`.) Division and remainder work on the unsigned
representatives, with the same zero rules, and so does the order. The words
have `&`, `|`, `^`, `!`, `shift_left` and `shift_right`, written `<<` and
`>>`, `rotate_left` and `rotate_right`; a shift by the width or more is
zero. They count their bits as Rust's integers do: `count_ones`,
`trailing_zeros`, the index of the lowest set bit, and `leading_zeros`,
each a `Nat`, and the last two the width for zero; `count_zeros`,
`leading_ones` and `trailing_ones` count the complement's. `Int` has no bitwise
operations. `wrap` keeps the destination's low bits, whether the input is a `Nat` or
another word: `U8.wrap(256)` is 0 and `U8.wrap(300)` is 44.
Use `from_nat` when a value must fit: `U8.from_nat(300)` returns
`Err(TooBig)`. Exact widening, such as `U64.of_u8`, cannot wrap.
On word types, `of_nat` is a compatibility spelling that wraps, not the
constructor used for literals.

Each word is held in machine words, and so is its arithmetic. A `U32`'s
sums and products are evaluated at 64 bits and narrowed after. A `U64`'s
exact sum or product can pass 64 bits, but its low 64 bits are the sum or
product of its operands' low bits, so the compiler recognizes the
remainder by 2^64 and works it out at 64 bits, wrapping: one `add` or
`imul` on x86-64, and the same words carried on wasm32 and the 6502. A
hash loop of `U64` multiplications that took 2.6 s as naturals takes
0.01 s.

## Rationale

### Why does a numeral take its type from context?

So that one spelling serves every integer type, with no suffixes like
Rust's `3u8` and no casts. Generic code needs nothing more: `double` above
works for naturals and bytes alike. The list of types is closed so that a
numeral always means an exact integer: each type on it either holds the
written value or rejects it at compile time. Haskell lets any `Num`
instance take a literal through `fromInteger`, so `300 :: Word8` is
`44`, with at most a warning.

The cost is that a type of your own takes no numeral; you write
`Money.of_nat(7)`, a conversion the reader can see.

### Why is `Nat` arbitrary-precision rather than a machine word?

Because overflow is a silent wrong answer, and Faun has no trap to turn it
into a loud one. A fixed-width `Nat` would have to wrap, which is what the
words already are, so `Nat` keeps the other meaning: a count is the count.
Spectral-norm shows the difference. C's 32-bit `int` version of its matrix
entry overflows past about `n = 23,000`, and Faun's `Nat` version neither
wraps nor needs a declaration.

What keeps it fast is that most numbers are small. Small naturals are held
inside the word, and range analysis drops the tag test where it can prove a
bound. Recognizing operations by shape rather than by name keeps the library
the specification and gives a user's own types the same speed. A near miss
is safe: the definition runs as written.

The cost is real where nothing bounds a value. Spectral-norm's integer
entry took 1.04 s at `n = 1000`, against 0.048 s for the same program
computing it in `F64` and 0.031 s for C. A walk that matches no recognized
shape runs as written, one call per unit: `again(Succ(n)) -> again(n) + 1`
nests a million calls for a million and overflows the stack. Where a value
has a known width, a word is the recourse: n-body holds its step count in a
`U32`, as C holds it in an `int`, so the loop counts in a machine word
([n-body](../nbody-performance.md)).

### Why is natural subtraction monus?

A `Nat` has no negatives, and `sub` must answer one for every pair, so it
stops at zero. Monus is what the clauses say: take one from each until
either runs out. The standard library leans on it.
`Str.pad_end(text, width)` appends `" ".repeat(width - scalars(text))`
spaces, and text already wider gets none, with no comparison written.

The alternatives each cost more. Returning an `Int` would turn every
countdown's type over, and returning a `Result` would put a `?` on every
subtraction. The cost of monus is that a mistaken `a - b` with `b > a`
returns 0 quietly. Where that would be a mistake, `checked_sub` reports it,
and where the sign matters, work in `Int`:

```ruby
withdraw : (Nat, Nat) -> Result(Nat, [Negative])
withdraw(balance, amount) -> balance.checked_sub(amount)

expect withdraw(5, 3) == Ok(2)
expect withdraw(3, 5) == Err(Negative)
expect Int.of_nat(3) - 5 == -2
```

### Why are the words rings that wrap?

Because the programs that use fixed widths want modular arithmetic.
Hashes, checksums, random generators and ciphers are written in it.
`md5.fn` adds four `U32`s and rotates in one line, and the standard
library's hasher multiplies a `U64` by a prime:

```ruby ignore
(d, b + (a + f + k + words.get(g).ok_or(0)).rotate_left(s), b, c)
```

Wrapping is the definition, not a failure, so there is nothing to detect,
and every word has an additive inverse: `U8.of_nat(0) - 1` is `255`. Rust
traps on overflow in debug builds and wraps in release builds, so the same
program means two things. A `U8` means one thing everywhere.

The cost is that a word is not a small `Nat`, and the two should not feel
interchangeable. `from_nat` is the checked narrowing, and it is asked
twice: where a numeral is compiled, which catches the written mistake,
`U8` at `300`, and where a program calls it, for a value computed at run
time.

### Why does division by zero answer zero, and `a % 0` answer `a`?

Faun has no panic, so every arithmetic operation must answer something.
Zero is the quotient that keeps `a = (a / b) * b + a % b` true at `b = 0`,
provided `a % 0` is `a`. Lean's natural division does the same. Totality
also leaves the optimizer free to drop a division nothing reads, or to move
it. A division that could trap would be an effect, fixed in place
([computation](../computation.md)).

The cost is that a zero divisor gives a plausible answer rather than an
error, so test the divisor where zero means a mistake. Earlier designs
tried the other options. One trapped and offered checked variants, which
gave pure code a way to crash. Another returned `a % 0 = 0`, which breaks
the identity.

### Why Euclidean signed division?

So the remainder is never negative: `0 <= a % b < |b|` for any nonzero `b`
of either sign, and `%` is usable as an index or a position on a dial:
`-5 % 100` is `95`, not `-5`. The identity still holds, and on non-negative
operands the results have type `Nat`.

The cost is surprise for anyone from C, Rust or Java, whose `/` truncates.
`-7 / 2` is `-4` here and `-3` there. Python floors, which agrees for a
positive divisor but not a negative one: `7 % -3` is `-2` in Python and `1`
in Faun. Rust's `div_euclid` and `rem_euclid` give Faun's returns.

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
