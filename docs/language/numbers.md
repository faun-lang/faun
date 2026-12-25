# Numbers

| Type                      | Is                             | Overflow                 |
| ------------------------- | ------------------------------ | ------------------------ |
| `Nat`                     | a natural of any size          | none, and stops at zero  |
| `Int`                     | an integer of any size         | none                     |
| `U8`, `U16`, `U32`, `U64` | integers modulo `2^k`          | wraps                    |
| `F32`, `F64`              | IEEE 754 binary32 and binary64 | an infinity              |

Use `Nat` for a count, `Int` where a sign matters, and a word where the
width is part of the problem, as in hashes, ciphers and formats. A small `Nat`
runs as a machine word ([ranges](../ranges.md)).

These are ordinary types in the `faun` package. `Nat` is defined as
`Nat : [Zero, Succ(Nat)]`, and `+` on it is a recursive function. It does not run
that way, because the compiler can tell that the function is
[addition](../../src/barb/README.md#recognized-not-blessed).

## Numerals

- The context decides the type of an integer numeral. So does a method that only
  one integer type has: the `97` in `97.is_ascii_letter()` is a `U8`. Otherwise
  it is a `Nat`, or an `Int` if negated. It must fit: `300` at a `U8` is an
  error.
- Arithmetic between numerals must be exact, or it is an error. This covers `+`,
  `-`, `*` and `<<` where both sides are numerals, such arithmetic, or a name
  bound to either. Each step must fit the type, so `1 - 3 + 4` is an error at a
  `Nat` and `2` at an `Int`. After `n = 3`, `n - 5` is an error at a `Nat` too.
  A use elsewhere may decide the type of `chunk = 64 * 1024`, but it cannot
  change the value. To wrap, write `U16.wrap(64 * 1024)`.
- A numeral with a point or an exponent is a float. It rounds to the
  nearest `F64` or, where context requires it, `F32`, with ties to even.
  For example, `1e-4` at an `F64` means `F64.round_of_decimal(1, 4)`.
  An integer numeral never gives a float. Write `3.0` for three as a float.
- `0x` and `0b` start a numeral in base 16 and base 2.
- A character such as `'a'` is a numeral for its scalar value. At a `U8` it must
  be ASCII, since any other is several bytes of UTF-8.
- A type of your own takes no numeral. A type variable in a signature
  takes one if its bounds include `a.from_nat : Nat -> Result(a, e)`. The
  definition can then be called only at an integer type.

The [style guide](../STYLE.md#conversions) describes how conversions are named.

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

`a == (a / b) * b + a % b` holds for all integers, including when `b` is zero.
`&`, `|`, `^` and the shifts work on `Nat` and the words, and `!` and the
rotations only on words. A shift by a word's width or more is zero.

## Floats

- `+`, `-`, `*`, `/`, `sqrt`, `fma`, `exp`, `log`, `tanh`, `sin` and `cos` return
  the exact result rounded once, with ties to even.
- A result has the same bits on every target and at compile time. `a * b + c` is
  never fused into one operation. Call `fma` for that.
- There are no rounding modes and no flags. An invalid operation returns the NaN.
- There is one NaN. A program cannot read its sign or payload, so a program gives
  the same result on machines whose NaNs differ in them.
- `==` and `<` use `compare`, which is IEEE 754's `totalOrder`: the NaN equals
  itself and comes last, and `-0.0 < 0.0`. So a float works as a key. The
  standard's own comparisons are `numeric_equals` and `partial_compare`.
- `inspect` writes the shortest text that reads back as the same value.
- A float cannot be a pattern. Test it in a guard.
- Only `F64` has `sin` and `cos`, and neither type has `tan` or `pow`.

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

- **Why does `Nat` have any size?** With a fixed size, a result that overflows
  would be silently wrong, because Faun has no trap to report it. The cost is a
  test of a tag wherever no range is proved.
- **Why does subtraction stop at zero?** It must return a `Nat`. An `Int`
  would change the type of every countdown, and a `Result` would put a `?` on
  each. The cost is a silent `0` where the operands were swapped.
- **Why must arithmetic between numerals be exact?** Its result is known when the
  program is compiled. If it wraps or stops at zero, that is a mistake, and the
  compiler can report it. Otherwise a type decided in another package could change
  a constant.
- **Why is division by zero zero?** There are no panics, and zero keeps the
  identity above. The compiler may also drop or move a division. The cost is
  a plausible number where there was a mistake, so test the divisor.
- **Why Euclidean?** A remainder is then never negative, so `i % n` can be used as
  an index. C and Rust truncate, so `-7 / 2` is `-3` there and `-4` here.
- **Why is `3` never a float?** An integer numeral is exact, and an `F64` is
  exact only to `2^53`. The `2.0` in `x * 2.0` shows that the result may round.
- **Why does the NaN equal itself?** `Map`, `Set` and a record's equality
  need every value to equal itself. The cost is that `-0.0 == 0.0` is false.
