# Numbers

This note owns Faun's integers: how a numeral gets its type, the
arbitrary-precision `Nat` and `Int`, the fixed-width words `U8`, `U16`, `U32`
and `U64`, and what arithmetic returns at its edges: subtraction below
zero, division by zero and the sign of a remainder. Floats have their own
note.

## Numerals

- **Context decides** whether an integer literal is a `Nat`, `Int`, `U8`,
  `U16`, `U32` or `U64`. With no other context it is a `Nat`, or an `Int`
  if negated. The list is closed: a custom type does not gain literal
  syntax by defining a conversion from `Nat`.
- **In an unsigned function**, a numeral that only the called members
  constrain is decided by each call of the function. In `double(x) ->
  x.mul(2)` the `2` takes the type of `x`, so `double` works for the six
  integer types and not for every type with `mul`.
- **In a signed generic function**, a numeral at a type variable is
  rejected at the numeral. A type of one's own takes no numeral, so the
  value comes from a parameter, or from a member the signature requires,
  such as `a.two : a`.
- **A value's numeral has one type**, as a local's does. `n = 200` is one
  type at every use, the one its uses across the program agree on
  ([types](../types.md#signatures)).
- **The called members choose among the numeral types alone.** A
  numeral's method, and a method of what that returns, is one of those
  types' methods, so `'7'.is_digit()` is a `U8` whatever else in scope has
  an `is_digit`.
- **The default applies last**, after the arguments, the result, the
  called members and their bounds. All undecided numerals take their
  defaults together, so the order of a definition's calls does not matter.
  A numeral that is negated, or any of whose members is `neg`, defaults to
  an `Int`, so `x = 5` then `-x` is `-5`, as `-(2 + 3)` is.
- **A numeral at an `Int` or a word** is shorthand for what the type's
  `from_nat` returns for the number written, evaluated at compile time. So
  `300` or `-1` written where a `U8` is expected is rejected, as a pattern
  or an expression. No bound is declared beside the type. The error is
  about what is written, not what is computed: `U8.wrap(300)` is `44`.
- **A character literal** is its Unicode scalar value, and at `U8` only
  ASCII is allowed ([strings](strings.md)).
- **A numeral with a point or an exponent**, such as `1.5` or `1e-4`,
  belongs to the floats, and a numeral with neither never does
  ([floats](floats.md)). An integer literal is digits alone, in base 10,
  in base 16 after `0x`, or in base 2 after `0b`.

## `Nat` and `Int`

Both are ordinary types in the standard library, `Nat : [Zero, Succ(Nat)]`
and `Int : [Pos(Nat), NegSucc(Nat)]`, with arithmetic written as clauses
over their constructors (`nat.fn`, `int.fn`). `NegSucc(n)` is `-(n + 1)`, so
zero is only `Pos(0)` and every integer has one representation. A program
writes numerals, and imports a constructor from `std` where it needs one
([why](../forms/modules.md#why-does-the-prelude-leave-out-the-constructors-of-numbers-and-lists)).

`Int.abs` returns a `Nat`. There is no `Int.gcd`: the divisor of two
integers is `Nat.gcd(a.abs(), b.abs())`, a natural whatever the signs.

Arithmetic returns a value for every argument. At the edges:

| Expression           | Result          | Rule                             |
| -------------------- | --------------- | -------------------------------- |
| `3 - 5`              | `0`             | natural subtraction is monus     |
| `3.checked_sub(5)`   | `Err(Negative)` | the checked form                 |
| `7 / 0`, `7 % 0`     | `0`, `7`        | the same for every type          |
| `-7 / 3`, `-7 % 3`   | `-3`, `2`       | Euclidean: no negative remainder |
| `7 / -3`, `7 % -3`   | `-2`, `1`       | the divisor's sign is not kept   |
| `U8.wrap(3) - 5`     | `254`           | the words are rings              |
| `U8.wrap(255) * 255` | `1`             |                                  |

`a = (a / b) * b + a % b` holds for every `a` and `b` of every type, zero
included.

## How a `Nat` runs

The clauses specify the operations and are not how they run. Barb
recognizes a definition by the shape of its equations, never by its name,
and compiles a call of it as one operation: addition, monus,
multiplication, division, remainder, comparison, power and the bitwise
walks ([Barb](../../compiler/barb.md)). A program's own counting type, `Tally :
[Empty, Mark(Tally)]` with a `plus` written as `Nat.add` is, is recognized
the same way. `faun emit barb` shows what was recognized.

A modular power is written `base.pow(exponent) % modulus`. The compiler
reduces after each multiplication and does not build the full power. A
zero modulus leaves the power unreduced, and a modulus of one gives zero
even at exponent zero, as the unfused expression does.

A small natural is stored in one machine word with no allocation, and a
larger one is a reference-counted object of digits. Where range analysis
proves a bound, the value is a plain word with no tag test
([ranges](../../compiler/ranges.md)). When memory for naturals runs out, the
program ends with status 2.

## The words

`U8`, `U16`, `U32` and `U64` are `Nat` behind a private constructor, and
every operation reduces its result modulo `2^k`. Division, remainder and
the order use the unsigned representatives, with the same zero rules. The
words have the bitwise operators, shifts and rotations, and `Int` has none.
A shift by the width or more is zero.

There are three conversions into a word. `wrap` reduces modulo `2^k`,
whether the input is a `Nat`, an `Int` or another word, so a value's low
bits are kept and `U8.wrap(-1)` is `255`. It takes any value with a
`to_int`. `from_nat` is for a value that must fit, and returns
`Err(TooBig)` otherwise. Exact widening, such as `U64.of_u8`, cannot wrap.
The other way, every word's `to_nat` and `to_int` return the word's value.

Word arithmetic compiles to machine arithmetic: a `U64` product is one
multiplication.

## Rationale

### Why does a numeral take its type from context?

One spelling then serves every integer type, with no suffixes like Rust's
`3u8` and no casts, and generic code such as `double(x) -> x.mul(2)` needs
nothing more. The list of types is closed so that a numeral always means an exact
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
it: `3.checked_sub(5)` is `Err(Negative)`. Where the sign matters, use
`Int`: `Int.of_nat(3) - 5` is `-2`.

### Why are the words rings that wrap?

The programs that use fixed widths need modular arithmetic. Hashes,
checksums, random generators and ciphers are written in it. The
[md5](https://github.com/faun-lang/md5) library adds four `U32`s and
rotates in one line, and the standard library's hasher multiplies a `U64`
by a prime.

Wrapping is the definition, not a failure, so there is nothing to detect,
and every word has an additive inverse: `U8.wrap(0) - 1` is `255`. Rust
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

## History

- **2026-12-15:** `U8.of_nat` through `U64.of_nat` were removed. They
  wrapped, where an `of_` name promises an exact conversion. `wrap` took
  their place, and `from_nat` stays the checked narrowing. `Nat` gained
  `of_u8` through `of_u64`.
- **2026-12-16:** a word's `wrap` took any value with a `to_nat`, which
  left out `Int`. It takes any value with a `to_int`, which `Nat`, `Int`,
  `Bool` and every word have, and `Int` gained `of_u8` through `of_u64`.
- **2026-12-17:** a numeral's methods became the numeral types' alone.
  Before, any type in scope with a method that fit could be chosen.
- **2026-12-17:** a top-level value's numeral got one type, fixed by the
  value's uses across the program. Before, it stayed generic and took a
  type at each use.
- **2026-12-17:** a numeral whose members include `neg` defaults to `Int`
  wherever it is written. Before, `x = 5` then `-x`, and `-(2 + 3)`, were
  rejected because the numeral defaulted to `Nat`.
- **2026-12-17:** a numeral at a signature's type variable stopped
  suggesting a `from_nat` bound, which only the numeral types meet.
- **2026-12-18:** `Nat.of_u8` through `Nat.of_u64` and `Int.of_u8`
  through `Int.of_u64` were removed. Each was a duplicate of the word's
  `to_nat` or `to_int`.
- **2026-12-19:** a numeral with an exponent and no point, such as
  `1e-4`, was rejected. It became a float, as one with a point is.

## Related

- [Floats](floats.md): the numerals with a point or an exponent, and
  conversions from integers
- [Strings](strings.md): character literals in byte positions, and
  `inspect`
- [Operators](../forms/operators.md): `+`, `%`, `&` and `<` as methods
- [Pattern matching](../forms/pattern-matching.md): numerals and ranges as
  tests
- [Types](../types.md): inference, and the `where` bounds generic
  arithmetic uses
- [Memory](../../compiler/memory.md): the reference counting large naturals
  share with every other cell
