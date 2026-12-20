# Floats

This note owns `F32` and `F64`, IEEE 754 binary32 and binary64: how a float
is written, how it converts to and from integers, bits and text, what each
operation returns, and how floats compare and hash. The standard library's
`float/format.fn` points here for the contract. How the compiler runs
floats, and why they are defined in Faun source, is in
[floats in the compiler](../../compiler/floats.md).

## Writing a float

A numeral with a point or an exponent is a float, and only a float: `1.5`,
`0.1`, `1.0e-12`, `2.5E2`, `1e-4`. A point has digits on both sides, and
an exponent is an `e` or `E`, an optional `+` or `-`, and digits. Its
position makes it an `F32` or an `F64`, and where nothing decides it is an
`F64`. A numeral with neither is never a float: `3` where an `F64` is
expected is rejected, and `3.0` or `3e0` is the float three.

A numeral with a point or an exponent is a call of its type's
`of_decimal`, evaluated at compile time. `of_decimal(n, k)` is the nearest
float to `n / 10^k`, ties to even, so `1.5` at an `F64` is
`F64.of_decimal(15, 1)`, and `1e-4` is `F64.of_decimal(1, 4)`. It is the one
`of_` conversion that rounds, since most decimals, such as `0.1`, have no
exact float. A value too large for the format is an infinity, and one too
small is `0.0`.

A float cannot be a pattern. A clause tests a float in a guard.

## Converting to a float

A conversion's name says whether it may round
([style](../../development/STYLE.md#conversions)):

- **`of_*` is exact.** It exists only where every value of the source
  fits: `F32.of_u8` and `of_u16`, `F64.of_u8`, `of_u16` and `of_u32`, and
  `F64.of_f32`.
- **`round_of_*` rounds** to the nearest float, ties to even. A value too
  large becomes an infinity of its sign. Both floats have `round_of_nat`,
  `round_of_int`, `round_of_u32` and `round_of_u64`, so generic code can
  require one of either float, though `F64.round_of_u32` never rounds.
  `F32.round_of_f64` also rounds a value too small to a zero of its sign.
- **`from_*` is checked.** `from_nat`, `from_int` and `F32.from_f64` return
  `Err(Inexact)` where they would round. `F64.from_f32` never fails, and
  its error row is empty.

| Source       | `F32`                      | `F64`                     |
| ------------ | -------------------------- | ------------------------- |
| `U8`, `U16`  | `of_u8`, `of_u16`          | `of_u8`, `of_u16`         |
| `U32`        | `round_of_u32`             | `of_u32`, `round_of_u32`  |
| `U64`        | `round_of_u64`             | `round_of_u64`            |
| `Nat`, `Int` | `round_of_*` and `from_*`  | `round_of_*` and `from_*` |
| a float      | `round_of_f64`, `from_f64` | `of_f32`, `from_f32`      |
| a numeral    | `of_decimal`               | `of_decimal`              |

Every integer of magnitude up to `2^24` is exact at `F32`, and every one up
to `2^53` at `F64`. Past that, only some are. A word converts through its
`to_nat` where it must fit exactly: `F32.from_nat(w.to_nat())`.

```ruby
expect F64.from_nat(2.pow(53) + 1) == Err(Inexact)
expect F64.round_of_nat(2.pow(53) + 1) == 9007199254740992.0
expect F64.from_nat(2.pow(53) + 2) == Ok(9007199254740994.0)
expect F64.round_of_nat(2.pow(1024)) == F64.infinity
expect F32.from_f64(0.1) == Err(Inexact)
expect F32.from_f64(0.5) == Ok(0.5)
expect F64.of_f32(0.1) == 0.10000000149011612
```

## Converting from a float

A float becomes an integer only through `integer_part`, which returns the
integer exactly, rounded toward zero, or `Err(NotFinite)` for the NaN or an
infinity. The other roundings return a float with an integer value, so
they never fail:

| Method       | Rounds                          | `-2.5` | `2.5` |
| ------------ | ------------------------------- | ------ | ----- |
| `trunc`      | toward zero                     | `-2.0` | `2.0` |
| `floor`      | toward negative infinity        | `-3.0` | `2.0` |
| `ceil`       | toward positive infinity        | `-2.0` | `3.0` |
| `round`      | to nearest, ties away from zero | `-3.0` | `3.0` |
| `round_even` | to nearest, ties to even        | `-2.0` | `2.0` |

```ruby
expect (-2.5).integer_part() == Ok(-2)
expect F64.nan.integer_part() == Err(NotFinite)
expect (-2.5).floor() == -3.0
expect 2.5.round_even() == 2.0
```

## Bits

`to_bits` returns a float's IEEE 754 pattern as a `U32` or a `U64`, and
`of_bits` reads one back. Every value other than the NaN round-trips
exactly, zeros, infinities and subnormals included.

The NaN has one pattern. `of_bits` reads every NaN pattern, of any sign or
payload, as the NaN, and `to_bits` gives the NaN one pattern, `0x7fc00000`
for an `F32` and `0x7ff8000000000000` for an `F64` ([one NaN](#one-nan)).
So a format that stores floats as bits gets every number back exactly, and
every NaN back as that one pattern.

```ruby
expect 1.5.to_bits() == 0x3ff8000000000000
expect F64.of_bits(0x3ff8000000000000) == 1.5
expect F64.of_bits(0xfff8000000000001) == F64.nan
expect F64.of_bits(0xfff8000000000001).to_bits() == 0x7ff8000000000000
```

## Text

- **`inspect`** writes the shortest decimal that reads back as the value,
  and of those the one closest to it. It always writes a float numeral,
  with a point, or `NaN`, `Infinity` or `-Infinity`. A magnitude from
  `0.0001` up to `1.0e16` is written plainly, and any other in the exponent
  form. A splice writes a float with `inspect`.
- **`from_str`** reads a decimal and rounds it once to the nearest float,
  ties to even, or returns `Err(Malformed)`. It reads every text `inspect`
  writes, and also a `+` before the number or in the exponent, `E`, no
  point, and digits on one side of the point only. It reads no space. A value too large for the
  format reads as an infinity. So `from_str(x.inspect())` is `Ok(x)` for
  every `x`. `from_utf8` reads the same text given as bytes.
- **`to_fixed`, `to_exponent` and `to_precision`** round the exact value
  once at the last digit they write, ties to even. `to_fixed` writes a
  number of digits after the point, `to_exponent` a number of digits after
  the point in the exponent form, and `to_precision` a number of
  significant digits. Each writes the NaN and the infinities as `inspect`
  does.

```ruby
expect 0.1.inspect() == "0.1"
expect (-0.0).inspect() == "-0.0"
expect 1.0e16.inspect() == "1.0e16"
expect 0.00001.inspect() == "1.0e-5"
expect F64.from_str("2.5E+2") == Ok(250.0)
expect F64.from_str(".5") == Ok(0.5)
expect F64.from_str("+1.5") == Ok(1.5)
expect F64.from_str("1.0e400") == Ok(F64.infinity)
expect F64.from_str(" 1.0") == Err(Malformed)
expect 0.1.to_fixed(20) == "0.10000000000000000555"
expect 0.125.to_fixed(2) == "0.12"
expect (-0.001).to_fixed(2) == "-0.00"
expect 1234.5.to_exponent(2) == "1.23e3"
expect 123.456.to_precision(4) == "123.5"
expect 123456.0.to_precision(3) == "1.23e5"
```

## Arithmetic

Every operation keeps these rules. `examples/floats/` checks each of them
at both widths.

- **Correctly rounded.** `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and
  `F64.product_error` compute the exact result and round it once, to
  nearest, ties to even, as the standard specifies.
- **No modes and no flags.** There is no rounding mode, no status flag and
  no trap. An invalid operation, such as `0.0 / 0.0`, returns the NaN.
  Overflow returns an infinity, and a nonzero value divided by zero returns
  an infinity with the quotient's sign. Subnormals are ordinary values.
- **No contraction.** `a * b + c` rounds twice. `fma(a, b, c)` rounds once,
  and nothing else does.
- **The same bits everywhere.** Each operation returns the same result on
  every target and when the compiler evaluates it at compile time.

`F64` has `sin` and `cos`, correctly rounded for every input like the
operations above: `sin(x)` is the exact sine of `x` rounded once, to
nearest, ties to even. A NaN or an infinity gives the NaN. `F32` has
neither, and the standard library has no other transcendental function: no
`exp`, `log` or `tan`.

```ruby
expect 0.1 * 10.0 - 1.0 == 0.0
expect 0.1.fma(10.0, -1.0) == 5.551115123125783e-17
expect 1.0 / 0.0 == F64.infinity
expect 1.0e22.sin() == -0.8522008497671888
expect (-0.0).sin() == -0.0
```

## One NaN

A NaN's sign and payload are not part of its value: there is one NaN,
`F64.nan` or `F32.nan`. The only methods that read a pattern, `to_bits`,
`cmp` and `sign_bit`, read every NaN as that one. So the NaN negated is the
NaN, its `sign_bit()` is `False`, and no program can tell two NaNs apart.

## Equality and order

`cmp` is the standard's total order (IEEE 754 clause 5.10) over values with
one NaN: `-Infinity`, the negatives, `-0.0`, `0.0`, the positives,
`Infinity`, then NaN. As for every ordered type, `equals` and `<` read
`cmp` ([operators](../forms/operators.md)). So a NaN equals itself and can
be a `Map` key, `-0.0 != 0.0`, and `-0.0 < 0.0`. IEEE 754's arithmetic
comparisons have their own names, `numeric_equals` and `partial_cmp`.

`partial_cmp` agrees with `cmp` except on a NaN, which is `Err(Unordered)`,
and on the two zeros, which are `Ok(Eq)`. `min` and `max` follow the total
order, so `F64.nan.max(1.0)` is the NaN. `hash_into` writes `to_bits`, so
equal values hash alike.

```ruby
expect F64.nan == F64.nan & !F64.nan.numeric_equals(F64.nan)
expect -0.0 < 0.0 & (-0.0).numeric_equals(0.0)
expect 1.0.partial_cmp(F64.nan) == Err(Unordered)
```

## Rationale

### Why is `3` never an `F64`?

A plain numeral means an exact integer, and every type it may have
represents the value or rejects it. An `F64` represents every integer only
up to `2^53`, so `9007199254740993` at an `F64` would silently be one less.
The point says which arithmetic applies. A reader of `x * 2` knows it is
exact, and a reader of `x * 2.0` knows it rounds. `1.5` is never a `Nat`
for the same reason.

The cost is paid by generic code. `double(x) -> x.mul(2)` works for every
integer type but is rejected at `F64`, since its `2` cannot be a float.
Write `x + x`, or take the constant as a parameter.

### Why does a NaN equal itself?

`Map`, `Set`, `contains` and derived record equality use `equals`, and they
need an equivalence. Under IEEE 754's `==` a NaN key can be inserted and
never found, and a `Set` can contain it many times. In Faun every ordered
type has `equals` from its `cmp`, so the two cannot disagree. The standard
already defines a total order, so none was invented. The same reasoning
makes `-0.0` and `0.0` two values, as their patterns are.

The cost is that `-0.0 == 0.0` is false, and that `<` is the total order,
so `1.0 < F64.nan` is true where IEEE 754's comparison says false. Code
that needs those results names them: `numeric_equals`, `partial_cmp`,
`is_nan`.

### Why one NaN?

Hardware disagrees about NaN bits: two machines may return NaNs of
different signs for `0.0 / 0.0`, and wasm leaves the bits open. Faun
returns the same result on every target, so those bits must not reach a
program. The methods that read a pattern read every NaN as one, so no
operation needs to choose its NaN's bits. The cost: a format that stores
floats as bits does not keep NaN payloads.

### Why no rounding modes or exception flags?

Both are state. A mode changes what every later operation means, and a flag
records what earlier ones did. A pure function can have neither. The cost
is that inexactness and underflow cannot be detected afterwards, and
interval arithmetic would need directed operations, which do not exist.

### Why are `sin` and `cos` correctly rounded?

So they return the same bits on every target and at compile time, as the
other operations do. A sine that is only usually within one unit in the
last place depends on which inputs each machine's version misses.

### Why not contract `a * b + c` into an `fma`?

It changes the result: `0.1 * 10.0 - 1.0` is `0.0`, and
`0.1.fma(10.0, -1.0)` is not. A compiler that fused where the machine
allowed it would return different results on different machines. `fma`
requests one rounding, on every target.

## History

- **2026-12-16:** `F32.of_nat`, `of_int`, `of_u32` and `of_u64`, and
  `F64.of_nat`, `of_int` and `of_u64`, rounded. They became `round_of_*`,
  and `F64` gained `round_of_u32` to match `F32`. Every remaining `of_*` is
  exact.
- **2026-12-16:** a float became the other float only through text. `F64`
  gained `of_f32` and `from_f32`, and `F32` gained `round_of_f64` and
  `from_f64`.
- **2026-12-18:** this note described how each target runs floats and what
  each operation costs there. That moved to
  [floats in the compiler](../../compiler/floats.md), and this note keeps
  what a program can observe.
- **2026-12-19:** `from_str` rejected a `+` before the number, and the
  floats had no `from_utf8`. A `+` came to be read, and `from_utf8` was
  added.
- **2026-12-19:** a float numeral needed a point, so `1e-4` was rejected
  and written `1.0e-4`. A numeral with an exponent and no point became a
  float, as `from_str` already read it.

## Related

- [Numbers](numbers.md): numerals without a point or an exponent, and the
  integers floats convert from
- [Operators](../forms/operators.md): `cmp`, and how `equals` and `<` read
  it
- [Collections](collections.md): hashing, and why keys need a lawful
  `equals`
- [Floats in the compiler](../../compiler/floats.md): how each operation
  runs, and why floats are defined in Faun source
