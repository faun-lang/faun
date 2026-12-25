# Numbers

| Type                      | Is                             | Overflow                 |
| ------------------------- | ------------------------------ | ------------------------ |
| `Nat`                     | a natural of any size          | none, and stops at zero  |
| `Int`                     | an integer of any size         | none                     |
| `U8`, `U16`, `U32`, `U64` | integers modulo `2^k`          | wraps                    |
| `F32`, `F64`              | IEEE 754 binary32 and binary64 | an infinity              |

Use `Nat` for a count, `Int` where a sign matters, and a word where the
width is part of the problem: hashes, ciphers, formats. A small `Nat` runs
as a machine word ([ranges](../ranges.md)).

They are ordinary types in `faun`. `Nat : [Zero, Succ(Nat)]` is a natural's
definition and not how it runs, since the compiler recognizes arithmetic
[by its shape](../../src/barb/README.md#recognized-not-blessed).

## Numerals

- **Context decides an integer's type.** So does a method that only one
  integer type has: the `97` in `97.is_ascii_letter()` is a `U8`. Otherwise
  it is a `Nat`, or an `Int` if negated. It must fit: `300` at a `U8` is an
  error.
- **Arithmetic between numerals is exact,** or it is an error: `+`, `-`, `*`
  and `<<` where both sides are numerals, such arithmetic, or a name bound to
  either. Each step must fit the type, so `1 - 3 + 4` is an error at a `Nat`
  and `2` at an `Int`, and after `n = 3` so is `n - 5`. A use elsewhere may
  decide the type of `chunk = 64 * 1024`, and never its value. To wrap, write
  `U16.wrap(64 * 1024)`.
- **A numeral with a point or an exponent is a float.** It rounds to the
  nearest `F64` or, where context requires it, `F32`, with ties to even.
  For example, `1e-4` at an `F64` means `F64.round_of_decimal(1, 4)`.
  An integer numeral never gives a float. Write `3.0` for three as a float.
- **`0x` and `0b`** write base 16 and base 2.
- **A character, `'a'`, is a numeral,** its scalar value. At a `U8` it must
  be ASCII, since any other is several bytes of UTF-8.
- **A type of your own takes no numeral.** A type variable in a signature
  takes one if its bounds include `a.from_nat : Nat -> Result(a, e)`. The
  definition can then be called only at an integer type.

How conversions are named is in the [style guide](../STYLE.md#conversions).

## Byte order

`U16`, `U32` and `U64` accept one argument per byte. For example,
`U16.of_be_bytes(0x12, 0x34)` and `U16.of_le_bytes(0x34, 0x12)` both give
`0x1234`. The inverse methods return tuples. Use `to_be_bytes` for the
most significant byte first and `to_le_bytes` for the least significant
byte first. The target's byte order has no effect.

## Every operation returns

| Expression         | Result            | Rule                                       |
| ------------------ | ----------------- | ------------------------------------------ |
| `n - 5`            | `0`               | a `Nat` stops at zero: `n` is given as `3` |
| `n.checked_sub(5)` | `Error(Negative)` | the checked form                           |
| `n.distance(5)`    | `2`               | how far apart, in either order             |
| `7 / 0`, `7 % 0`   | `0`, `7`          | for every integer type                     |
| `-7 / 3`, `-7 % 3` | `-3`, `2`         | Euclidean: a remainder is never negative   |
| `U8.wrap(3) - 5`   | `254`             | words wrap                                 |
| `1.0 / 0.0`        | infinity          | IEEE 754                                   |

`a == (a / b) * b + a % b` holds for all integers, zero included. `&`, `|`,
`^` and the shifts work on `Nat` and the words, and `!` and the rotations on
words alone. A shift by a word's width or more is zero.

## Floats

- **Correctly rounded.** `+`, `-`, `*`, `/`, `sqrt`, `fma`, `exp`, `log`,
  `tanh`, `sin` and `cos` return the exact result rounded once, ties to even.
- **The same bits everywhere,** on every target and at compile time. `a * b +
  c` is never fused: `fma` asks for that.
- **No modes and no flags.** An invalid operation returns the NaN.
- **One NaN.** Its sign and payload cannot be read, so machines that differ
  about them agree.
- **A total order.** `==` and `<` read `compare`, which is IEEE 754's
  `totalOrder`: the NaN equals itself and comes last, and `-0.0 < 0.0`. So a
  float works as a key. The standard's own comparisons are `numeric_equals`
  and `partial_compare`.
- **`inspect` writes the shortest text that reads back** as the same value.
- **A float is never a pattern.** Test it in a guard.
- `F64` alone has `sin` and `cos`, and nothing has `tan` or `pow`.

```ruby
expect F64.nan == F64.nan & !F64.nan.numeric_equals(F64.nan)
expect -0.0 < 0.0 & (-0.0).numeric_equals(0.0)
expect 0.1 * 10.0 - 1.0 == 0.0
expect 0.1.fma(10.0, -1.0) == 5.551115123125783e-17
expect F64.from_nat(2.pow(53) + 1) == Error(Inexact)
expect F64.round_of_nat(2.pow(53) + 1) == 9007199254740992.0
expect (-2.5).integer_part() == Ok(-2)
expect F64.nan.integer_part() == Error(NotFinite)
expect 1.0e16.inspect() == "1.0e16"
expect 0.125.to_fixed(2) == "0.12"
```

## Why?

- **Why does `Nat` have any size?** Overflow is a silent wrong result, and
  Faun has no trap to report it. The cost is a test of a tag wherever no
  range is proved.
- **Why does subtraction stop at zero?** It must return a `Nat`. An `Int`
  would change the type of every countdown, and a `Result` would put a `?` on
  each. The cost is a silent `0` where the operands were swapped.
- **Why must arithmetic between numerals be exact?** Nothing in it depends on
  a run, so a wrapped or stopped result is a mistake that can be reported. A
  type decided in another package would otherwise change a constant.
- **Why is division by zero zero?** There are no panics, and zero keeps the
  identity above. The compiler may also drop or move a division. The cost is
  a plausible number where there was a mistake, so test the divisor.
- **Why Euclidean?** `i % n` is then always an index. C and Rust truncate, so
  `-7 / 2` is `-3` there and `-4` here.
- **Why is `3` never a float?** An integer numeral is exact, and an `F64` is
  exact only to `2^53`. `x * 2.0` says that it rounds.
- **Why does the NaN equal itself?** `Map`, `Set` and a record's equality
  need an equivalence. The cost is that `-0.0 == 0.0` is false.
