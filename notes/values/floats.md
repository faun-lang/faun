# Floats

This note owns `F32` and `F64`, IEEE 754 binary32 and binary64: how a float
is written, what each operation returns, how floats compare and hash, and
why they are defined in Faun source. The standard library's
`float/format.fn` points here for the contract.

## Writing a float

A numeral with a point is a float, and only a float: `1.5`, `0.1`,
`1.0e-12`, `2.5E2`. Its position makes it an `F32` or an `F64`, and where
nothing decides it is an `F64`. Its value is the decimal correctly rounded.
A numeral without a point is never a float:

```
error: this numeral needs a decimal point to be an `F64`
  = help: write a decimal point: `3.0`
```

A decimal is rejected at a `Nat` or a word, and it cannot be a pattern: a
clause tests a float in a guard. Integers become floats through explicit,
correctly rounded conversions: `of_nat`, `of_int`, and `of_u8` through
`of_u64`. `from_nat` and `from_int` return `Err(Inexact)` where they would
round, so `F64.from_nat(2.pow(53) + 1)` is `Err(Inexact)`.

## The contract

Every exported operation keeps these rules. `examples/floats/` checks each
of them at both widths, with expected values from the host FPU.

- **Correctly rounded.** `add`, `sub`, `mul`, `div`, `sqrt` and `fma`
  compute the exact result and round it once, to nearest, ties to even, as
  the standard specifies. So do the conversions and the roundings to an
  integer value (`trunc`, `floor`, `ceil`, `round`, `round_even`).
  `integer_part` returns the integer exactly, or `Err(NotFinite)` for a NaN
  or an infinity.
- **One rounding, always.** There is no rounding mode, no status flag and no
  trap. An invalid operation returns the NaN, overflow returns an infinity,
  and a nonzero value over zero returns a signed infinity. Subnormals are
  ordinary values.
- **No contraction.** `a * b + c` rounds twice on every target. `fma(a, b,
  c)` rounds once, and nothing else does.
- **One NaN.** A NaN's sign and payload are not part of its value. The only
  methods that read a pattern, `to_bits`, `cmp` and `sign_bit`, read every
  NaN as one, `0x7ff8000000000000` for an `F64`.
- **Text round-trips.** `to_str` writes the shortest decimal that reads back
  as the value, always as a float literal: `1.0`, `0.1`, `-0.0`, `NaN`,
  `Infinity`, `1.5e21`. `from_str` reads any decimal correctly rounded, so
  the two compose to the identity. `to_fixed`, `to_exponent` and
  `to_precision` round the exact value once at the chosen digit.

```ruby
expect 0.1 + 0.2 != 0.3
expect 0.1.add(0.2).to_str() == "0.30000000000000004"
expect F32.add(0.1, 0.2) == 0.3
expect 0.1.fma(10.0, -1.0) != 0.1 * 10.0 - 1.0
expect 1.0 / 0.0 == F64.infinity & (0.0 / 0.0).is_nan()
expect 1234.5678.to_fixed(2) == "1234.57"
```

The standard library has no transcendental functions: no `exp`, `log` or
`sin`.

## Equality and order

`cmp` is the standard's total order (IEEE 754 clause 5.10) over values with
one NaN: `-Infinity`, the negatives, `-0.0`, `0.0`, the positives,
`Infinity`, then NaN. As for every ordered type, `equals` and `<` read
`cmp` ([operators](../forms/operators.md)). The hardware's comparisons have
their own names:

```ruby
expect F64.nan == F64.nan & -0.0 != 0.0 & -0.0 < 0.0
expect F64.numeric_equals(-0.0, 0.0) & !F64.numeric_equals(F64.nan, F64.nan)
expect F64.partial_cmp(F64.nan, 1.0) == Err(Unordered)
expect [F64.nan, 1.0, 0.0, -0.0].sort() == [-0.0, 0.0, 1.0, F64.nan]
expect Map.of_list([(F64.nan, 1)]).get(F64.nan).ok_or(0) == 1
expect Set.of_list([0.0, -0.0, 0.0]).len() == 2
```

`partial_cmp` agrees with `cmp` except on a NaN, which is `Err(Unordered)`,
and on the two zeros, which are `Ok(Eq)`. `min` and `max` follow the total
order, so `F64.nan.max(1.0)` is the NaN. `hash_into` writes `to_bits`, so
equal values hash alike.

## How floats run

`F32` and `F64` are Faun source under `std/float/`. Each operation unpacks
its operands, computes the exact result on unbounded naturals, and rounds
once.

Barb recognizes `add`, `sub`, `mul`, `div` and `sqrt` at each float's type
by a fingerprint of their code, checked against a table that `just bless`
writes. `of_nat` below `2^52` (`2^23` for `F32`) is recognized too. x86-64
emits one SSE2 instruction for a recognized call, and constant folding uses
the compiler's host arithmetic. wasm32 and the 6502 run the definitions, as
does every unrecognized operation: `fma`, `of_decimal`, the other
conversions and the text. Each of those costs thousands of instructions.

A stale table recognizes nothing, and a program is only slower for it. The
expectations in `examples/floats/` run twice, once compiled for the machine
and once on the definitions alone, and must agree. The suite is also built
with every float operation run from its definition
(`crates/cli/tests/walked_floats.rs`), since x86-64 otherwise never runs
that code.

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
Write `x + x`, or take the constant as a parameter. Haskell's `fromInteger`
accepts `3 :: Double`, and with it every integer literal in rounded
arithmetic.

### Why does a NaN equal itself?

`Map`, `Set`, `contains` and derived record equality use `equals`, and they
need an equivalence. Under the hardware's `==` a NaN key can be inserted
and never found, and a `Set` can contain it many times, as Python's
`float('nan')` keys show. In Faun every ordered type has `equals` from its
`cmp`, so the two cannot disagree. The standard already defines a total
order, so none was invented. The same reasoning makes `-0.0` and `0.0` two
values, as their patterns are.

The cost is that `-0.0 == 0.0` is false, and that `<` is the total order,
so `1.0 < F64.nan` is true where the hardware says false. Code that needs
the hardware's results names them: `numeric_equals`, `partial_cmp`,
`is_nan`. The total order costs little time, since a comparison is a
comparison of two words.

### Why one NaN?

Hardware disagrees about NaN bits. x86 and ARM return NaNs of different
signs for `0.0 / 0.0`, and wasm leaves the bits open. Faun returns the same
result on every target, so those bits must not reach a program.
Canonicalizing the NaN after every operation would cost a compare and a
blend each time. Instead the three methods that read a pattern read every
NaN as one, which costs nothing per operation. The cost: a codec that
writes floats as bits does not round-trip NaN payloads.

### Why no rounding modes or exception flags?

Both are state. A mode changes what every later operation means, and a flag
records what earlier ones did. A pure function can have neither. The cost
is that inexactness and underflow cannot be detected afterwards, and
interval arithmetic would need directed operations, which do not exist.

### Why are floats software-defined, with five operations recognized by their code?

The definition is then the specification, and it runs. Written over
unbounded naturals, each operation is its exact result and one rounding,
with the standard's special cases as clauses. It returns the same bits on
every target, including those with no float unit, and in the compiler's own
folding. Ori's oracle harness compared these definitions with the host FPU
over roughly 166,000 adversarial cases per width, so selecting an
instruction is a checked optimization, not the semantics.

Barb recognizes `Nat`'s addition by checking its equations by induction,
but no such check shows that a file of unpacking and rounding is IEEE 754
addition. So Barb recognizes the standard's routines by their exact code,
for five operations at two types. The frontend once named these five by
hand. Matching the code means a frontend bug cannot make Barb treat
anything else as a float operation.

The cost is speed wherever recognition does not reach: an unrecognized
operation costs thousands of instructions, and wasm32 and the 6502
recognize none. With every operation in its loop recognized, n-body's
x86-64 code uses `addsd`, `mulsd`, `divsd` and `sqrtsd`.

### Why not contract `a * b + c` into an `fma`?

It changes the result. `0.1 * 10.0 - 1.0` is `0.0`, and
`0.1.fma(10.0, -1.0)` is about `5.55e-17`. A compiler that fused when the
machine allowed it would return different results on different machines.
`fma` requests one rounding. It runs in software today, since it is not
recognized.

## Related

- [Numbers](numbers.md): numerals without a point, and the integers floats
  convert from
- [Operators](../forms/operators.md): `cmp`, and how `equals` and `<` read
  it
- [Collections](collections.md): hashing, and why keys need a lawful
  `equals`
- [Architecture](../machine/architecture.md): how a recognized call reaches a
  target's instruction
