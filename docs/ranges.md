# Ranges and floats

## Ranges

Barb computes a least and a greatest value for every number in a program, so
a `Nat` known to be small is stored in a machine word with no test. `faun
emit barb --facts` shows the result.

**What bounds a number:**

- A comparison, in the branch where it holds. The two sides stay related, so
  a later bound on one reaches the other.
- The call: a definition starts from the join of what its callers pass.
- A step: a parameter counting towards a tested number stops there, and one
  that counts up while another counts down is bounded by the sum.
- A length: no sequence is longer than the memory a target addresses, so any
  position in one fits a word.
- A total: at most the walk's count times the most a step adds.
- A list built `w * h` long: a position in it divided by `w` is at most `h`.
  A side may be a parameter less a constant, as `w - 2` is inside a border.
- An operation: a remainder is below its divisor, and a checked product
  bounds its operands.
- The target, for a value from outside: a byte read from a file is a byte
  because the routine says so.

**What does not:** a field has one range for every value built into it,
anywhere, and is related to nothing. An accumulator that no comparison
bounds stays a natural with an overflow test. Where a width is part of the
problem, use a word type.

Three rewrites exist for ranges:

- **A recursion over a tuple is passed its fields,** since a parameter can be
  related to others and a field cannot.
- **A counted walk is copied.** Where nothing bounds the count, the call
  tests whether it is at most half a word and runs a copy in which products
  fit a word. The original runs otherwise.

- **Signed numbers that never meet are types of their own.** A sum builds
  its result into the fields it read, so one interval for every `Int` in the
  program bounded nothing.

### Signed numbers

An `Int` is a sign and a `Nat`, so a sum of two compares and branches. Barb
finds a match whose every arm computes one sum of products of the numbers it
reads (`Facts::signed_sum`), whatever the type is called. Where a word holds
the result, machine IR computes that sum in two's complement with no branch.
Where nothing bounds the numbers, it tests that both are small, and runs the
arms if not. A product of numbers without a bound stays as written.

A constructor that nothing in the program builds takes no arm, no tag and no
place in the layout, so an `Int` that is never negative is stored as a `Nat`.

### Why this analysis

- **Why pentagons,** intervals and `x < y`? A walk's bound relates two
  values, `i < len`, which intervals lose. Octagons, which also keep sums,
  were tried first: the few sums that mattered come from recursion itself,
  and without them the solver needs about 41% fewer instructions.
- **Why widen to thresholds?** A bound that keeps growing moves to the next
  number that means something: a machine width, a length limit, a tested
  constant. So the analysis ends with no limit on rounds.
- **Why once, after the schedule?** Reading ranges earlier, to fold
  comparisons, doubled compile time and made no program faster.

## Floats

`F32` and `F64` are Faun source over `U32` and `U64`, under `std/float`. The
definition is the specification: the exact result, rounded once. It returns
the same bits on every target and at compile time.

Barb recognizes `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `floor`, `ceil`,
`truncate` and `round_even` at both types, and `F64.product_error`, by a fingerprint of their code. A target then emits
its instruction, if it has one. Everything else runs as written, and so does every operation
on a target with no float unit. After editing one of these routines, write
the table again: `barb_recognition::float_table_matches_standard` with
`FAUN_BLESS=1`. A stale table costs speed, never results. The expectations in
`examples/floats` run both ways and must agree.

- **`fma`** is one instruction on AArch64 and from x86-64-v3, the default
  level. Below it, a program tests the processor once as it starts. wasm32
  runs the definition.
- **`F64.product_error(x, y)`** is what `x * y` lost to rounding. Without an
  `fma` it is Dekker's product, computed inline where that is exact.
- **`sin` and `cos`** are a port of CORE-MATH's, which are proved correctly
  rounded. They use `product_error`, and no target has an instruction for
  them.
- **Barb bounds a float's exponent,** since that is what float code tests:
  it removes the paths of `sin` and of `product_error` that cannot be taken.
