# Floats

This note owns `F32` and `F64`, IEEE 754 binary32 and binary64: how a float
is written, what each operation returns, how floats compare and hash, and
why they are defined in Faun source. The standard library's
`float/format.fn` points here for the contract.

## Writing a float

A numeral with a point is a float, and only a float: `1.5`, `0.1`,
`1.0e-12`, `2.5E2`. Its position makes it an `F32` or an `F64`, and where
nothing decides it is an `F64`. Its value is the decimal correctly rounded.
A numeral without a point is never a float.

A decimal is rejected at a `Nat` or a word, and it cannot be a pattern: a
clause tests a float in a guard. An integer becomes a float through a
conversion whose name says whether it may round
([style](../../development/STYLE.md#conversions)):

- **`of_*` is exact:** `F32.of_u8` and `of_u16`, and `F64.of_u8`, `of_u16`
  and `of_u32`, where every value of the source fits.
- **`round_of_*` rounds** to the nearest float, ties to even, and a value
  too large becomes infinity. Both floats have `round_of_nat`,
  `round_of_int`, `round_of_u32` and `round_of_u64`, so generic code can
  require one of either float, though `F64.round_of_u32` is exact.
- **`from_nat` and `from_int` return `Err(Inexact)`** where they would
  round. `F64.from_nat(2.pow(53) + 1)` is `Err(Inexact)`, and
  `F64.round_of_nat(2.pow(53) + 1)` is `2^53`.

One float becomes the other by the same names. `F64.of_f32` is exact,
since every `F32` is an `F64`, and `F64.from_f32` is it in an `Ok`.
`F32.round_of_f64` rounds to the nearest `F32`, ties to even: a value too
large becomes an infinity of its sign, one too small a zero of its sign,
and the NaN stays the NaN. `F32.from_f64` returns `Err(Inexact)` where it
would round, so `F32.from_f64(0.1)` is `Err(Inexact)` and
`F32.from_f64(0.5)` is `Ok(0.5)`.

## The contract

Every exported operation keeps these rules. `examples/floats/` checks each
of them at both widths, with expected values from the host FPU.

- **Correctly rounded.** `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and
  `F64.product_error` compute the exact result and round it once, to
  nearest, ties to even, as the standard specifies. So do the conversions.
  The operations that round to an integer value each have their own rule:
  `trunc` rounds toward zero, `floor` toward negative infinity, and `ceil`
  toward positive infinity. `round` and `round_even` round to the nearest
  integer value, but `round(2.5)` is `3.0` (ties away from zero) and
  `round_even(2.5)` is `2.0` (ties to even).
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
- **Text round-trips.** `inspect` writes the shortest decimal that reads back
  as the value, always as a float literal: `1.0`, `0.1`, `-0.0`, `NaN`,
  `Infinity`, `1.5e21`. `from_str` reads any decimal correctly rounded, so
  the two compose to the identity. `to_fixed`, `to_exponent` and
  `to_precision` round the exact value once at the chosen digit.

`F64` has `sin` and `cos`, correctly rounded for every input like the
operations above: `sin(x)` is the exact sine of `x` rounded once, to
nearest, ties to even. A huge argument is reduced exactly, so `1.0e22.sin()`
is `-0.8522008497671888`. A NaN or an infinity gives the NaN, and
`(-0.0).sin()` is `-0.0`. `F32` has neither, and the standard library has no
other transcendental function: no `exp`, `log` or `tan`.

## Equality and order

`cmp` is the standard's total order (IEEE 754 clause 5.10) over values with
one NaN: `-Infinity`, the negatives, `-0.0`, `0.0`, the positives,
`Infinity`, then NaN. As for every ordered type, `equals` and `<` read
`cmp` ([operators](../forms/operators.md)). So a NaN equals itself and can
be a `Map` key, `-0.0 != 0.0`, and `-0.0 < 0.0`. The hardware's comparisons
have their own names, `numeric_equals` and `partial_cmp`.

`partial_cmp` agrees with `cmp` except on a NaN, which is `Err(Unordered)`,
and on the two zeros, which are `Ok(Eq)`. `min` and `max` follow the total
order, so `F64.nan.max(1.0)` is the NaN. `hash_into` writes `to_bits`, so
equal values hash alike.

## How floats run

`F32` and `F64` are Faun source under `std/float/`. Each operation unpacks
its operands, computes the exact result on unbounded naturals, and rounds
once. `fma` is the exception: it computes on 64-bit words as musl's `fma`
does, with the exact product in two words and a sticky bit for what an
alignment drops, and rounds once.

Barb recognizes `add`, `sub`, `mul`, `div`, `sqrt` and `fma` at each
float's type, and `F64.product_error`, by a fingerprint of their code, checked against a table that
`just bless` writes. `round_of_nat` below `2^52` (`2^23` for `F32`) is recognized
too. x86-64, AArch64 and wasm32 emit the machine's instruction for a
recognized call, and constant folding uses the compiler's host arithmetic.
ARMv6-M and the 6502 run the definitions, as does every unrecognized
operation: `of_decimal`, the other conversions and the text. Each of those
costs thousands of instructions. No conversion between `F32` and `F64` is
recognized, though x86-64, AArch64 and wasm32 have an instruction for each:
every target runs the definition, which rounds once on naturals, so the
result is the same bits everywhere.

`fma` has an instruction on fewer machines. AArch64 emits `fmadd`. An
x86-64 program is built for x86-64-v3 unless `--level` names another, so it
assumes FMA3 and each call is one `vfmadd231sd`. FMA3 is not in x86-64's
baseline, so a program built with `--level x86-64-v1` or `x86-64-v2`, which
runs on processors older than Haswell, asks the processor once as it starts,
as Go's `math.FMA` does, and each call branches between `vfmadd231sd` and
the definition. Both return the same bits, so the branch cannot be observed.
A call costs about 6 instructions with FMA3 and 360 without. A level changes
only speed, never results: every level computes the same bits, and an image
runs only on processors that have its level. Core wasm has no fused
multiply-add, and relaxed SIMD's may round twice, so wasm32 runs the
definition, at about 700 units of fuel.

`F64.product_error(x, y)` is the rounding error of `x * y`, so that the two
sum to the exact product: by definition `x.fma(y, -(x * y))`, for every
input. Its definition is Dekker's product, which needs no `fma`, wherever
that is exact: both factors normal and below `2^996` and their exponents
summing to between `-970` and `1021`. Elsewhere it calls `fma`. Barb
recognizes it like `fma`. Where `fma` is an instruction, it is the product
and a fused multiply-subtract (`fnmsub` on AArch64, `vfmsub231sd` from
x86-64-v3). Elsewhere machine lowering writes the definition's test of the
exponents and Dekker's product inline, and calls the definition only past
Dekker's range; x86-64 below v3 branches between the two as for `fma`. A
call costs 3 instructions over the product at v3, 10 at v1 with FMA3 and
58 without, and about 120 units of fuel on wasm32.

`sin` and `cos` in `std/float/trig.fn` are ordinary source, built on the
recognized operations and `U64` arithmetic, so no target has an instruction
for them and none is needed. Their exact products are `product_error`. On
x86-64 they cost about 170 instructions a call for `|x| <= 3`, 220 at
x86-64-v1 with FMA3, against glibc's 90, and about 400 for `|x|` up to
`1e300`, where glibc takes 470. Without FMA3 a call costs about 370, and on
wasm32 about 770 units of fuel. Rarely, near a hard case, a slower exact
path takes about 2,200. Using either adds about 20 KB to an image, and both
about 25 KB.

A stale table recognizes nothing, and a program is only slower for it. The
expectations in `examples/floats/` run twice, once compiled for the machine
and once on the definitions alone, and must agree. The test suite also runs
them with every float operation run from its definition, since a target
with float instructions otherwise never runs that code.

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

### Why are floats software-defined, with their operations recognized by their code?

The definition is then the specification, and it runs. Written over
unbounded naturals or words, each operation is its exact result and one rounding,
with the standard's special cases as clauses. It returns the same bits on
every target, including those with no float unit, and in the compiler's own
folding. Ori's oracle harness compared these definitions with the host FPU
over roughly 166,000 adversarial cases per width, so selecting an
instruction is a checked optimization, not the semantics.

Barb recognizes `Nat`'s addition by checking its equations by induction,
but no such check shows that a file of unpacking and rounding is IEEE 754
addition. So Barb recognizes the standard's routines by their exact code,
for six operations at two types and `product_error` at `F64`. The
frontend once named the first five by hand. Matching the code means a frontend bug cannot make Barb treat
anything else as a float operation.

The cost is speed wherever recognition does not reach: an unrecognized
operation costs thousands of instructions, and ARMv6-M and the
6502 emit an instruction for none. With every operation in its loop recognized, n-body's
x86-64 code uses `addsd`, `mulsd`, `divsd` and `sqrtsd`.

### Why are `sin` and `cos` correctly rounded?

So they return the same bits on every target and in constant folding, as
the other operations do. A libm's `sin` is usually within one unit in the
last place, and libms differ in which inputs they miss, so a result would
depend on the machine. No target has a usable instruction: SSE2, AArch64
and wasm have none, and x87's `fsin` reduces with a 66-bit pi. The code is
a port of CORE-MATH's `sin` and `cos` (MIT), which proved correct rounding
for every input: a fast path with an error bound, and an exact path when
the bound cannot decide the rounding. The port is checked bit for bit
against CORE-MATH over its worst cases. CORE-MATH's exact products,
`fma(a, b, -a * b)`, are `product_error`.

### Why not contract `a * b + c` into an `fma`?

It changes the result. `0.1 * 10.0 - 1.0` is `0.0`, and
`0.1.fma(10.0, -1.0)` is about `5.55e-17`. A compiler that fused when the
machine allowed it would return different results on different machines.
`fma` requests one rounding, with an instruction where the machine has one
and the definition elsewhere.

## History

- **2026-12-16:** `F32.of_nat`, `of_int`, `of_u32` and `of_u64`, and
  `F64.of_nat`, `of_int` and `of_u64`, rounded. They became `round_of_*`,
  and `F64` gained `round_of_u32` to match `F32`. Every remaining `of_*` is
  exact.
- **2026-12-16:** a float became the other float only through text. `F64`
  gained `of_f32` and `from_f32`, and `F32` gained `round_of_f64` and
  `from_f64`.

## Related

- [Numbers](numbers.md): numerals without a point, and the integers floats
  convert from
- [Operators](../forms/operators.md): `cmp`, and how `equals` and `<` read
  it
- [Collections](collections.md): hashing, and why keys need a lawful
  `equals`
- [Architecture](../../compiler/architecture.md): how a recognized call reaches a
  target's instruction
