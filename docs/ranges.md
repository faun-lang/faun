# Ranges and floats

## Ranges

Barb computes a least and a greatest value for every number in a program. If a
`Nat` is known to be small, it is stored in a machine word and needs no
overflow test. `faun emit barb --facts` shows the ranges.

These things bound a number:

- A comparison bounds it in the branch where the comparison holds. The two
  sides stay related, so a later bound on one also applies to the other. A
  guard on an `Int`, such as `day is -1000000..1000000`, compiles to one test
  for positive numbers and one for negative numbers, and together they bound
  the `Int` on both sides.
- A definition's parameters start with a range that covers everything its
  callers pass.
- A parameter that counts towards a tested number stops there. If one
  parameter counts up while another counts down, their sum bounds the first.
- A sequence is never longer than the memory that the target can address, so
  any position in it fits a word.
- A total is at most the number of steps in the walk times the most that a
  step adds.
- If a list is built with `w * h` elements, a position in it divided by `w` is
  at most `h`. One side can be a parameter less a constant, such as `w - 2` for
  the part of a grid inside its border.
- A number that counts up by at most 8 at a time, from at most 2^62, is assumed
  to stay below 2^63 on a target with 64-bit words. See
  [counting](#counting-never-passes-a-word).
- Some operations bound their result or their operands. A remainder is less
  than its divisor, and a checked product bounds its operands.
- The target bounds values from outside the program. A byte read from a file
  is at most 255 because the routine's signature says so.

All the values that are built into a field share one range, wherever in the
program they are built, and the field isn't related to any other value. If no
comparison bounds an accumulator, and it isn't a count, it stays a natural with
an overflow test. Use a word type when the width is part of the problem.

Three rewrites give the analysis more to work with:

- A recursion over a tuple is changed to take the tuple's fields as separate
  parameters, because a parameter can be related to other values and a field
  can't.
- An innermost loop is copied if nothing bounds its count. The call tests
  whether the count is at most half a word. If it is, the program runs the
  copy, in which products fit a word, and otherwise it runs the original.
- Signed numbers that never meet each other become separate types. An `Int` is
  built from the fields of the numbers it was computed from, so if all of them
  shared one type, one interval would have to cover every `Int` in the
  program.

### Counting never passes a word

A walk often counts something that no comparison bounds, such as a position in
a record or the number of lines seen so far. Its count can only be large after
that many steps, and each step takes at least one instruction. At a billion
steps a second, counting by 8 from 2^62 to 2^63 takes 18 years. Barb therefore
assumes that it never happens, and keeps the count in a machine word without an
overflow test.

This is the one bound that is assumed and not proved. A program that did run
that long would get a wrong number. The assumption is limited so that no
program can reach it sooner:

- Each step adds at most 8. A longer step, or one whose size isn't bounded,
  isn't counting.
- Adding two counts isn't a step, because a number that is added to itself
  doubles.
- The first number is at most 2^62. A number read from input can be larger, so
  it needs a comparison first.
- A target with words of 32 bits or fewer doesn't use the rule, because a
  program can count that far in seconds.

### Why this analysis

- **Why pentagons,** intervals and `x < y`? The bound of a walk relates two
  values, `i < len`, and intervals alone can't express that. We first tried
  octagons, which also keep sums. The few sums that mattered can be read from
  the recursion itself, and without the others the solver needs about 41% fewer
  instructions.
- **Why widen to thresholds?** If a bound keeps growing, it moves up to the
  next useful number, such as a machine width, a length limit or a constant
  that the program tests against. There are only so many of these, so the
  analysis always ends.
- **Why once, after the schedule?** We tried computing ranges earlier too, to
  fold comparisons. It doubled compile time and made no program faster.

## Floats

`F32` and `F64` are written in Faun, over `U32` and `U64`, in `library/float`.
That code is also the specification: the exact result, rounded once. The bits
are the same on every target and at compile time.

Barb recognizes `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `floor`, `ceil`,
`truncate` and `round_even` at both types, and `F64.product_error`, by a
fingerprint of their code. If the target has an instruction for one of them,
it uses that. All other code runs as written, and so does every operation on a
target without a float unit.

After you edit one of these routines, write the table of fingerprints again by
running the test `barb_recognition::float_table_matches_standard` with
`FAUN_BLESS=1`. With an outdated table, programs still give the right results
but run slower. The expectations in `examples/floats` run both ways and must
agree.

- **`fma`** is one instruction on AArch64, and on x86-64 from x86-64-v3, which
  is the default level. Below that level, a program that uses `fma` tests the
  processor once as it starts. wasm32 runs the definition.
- **`F64.product_error(x, y)`** returns the part of `x * y` that was lost to
  rounding. Without an `fma` instruction, it is computed with Dekker's product,
  which is inlined where it is exact.
- **`sin`, `cos`, `exp`, `log` and `tanh`** are ported from CORE-MATH, whose
  versions are correctly rounded. They use `product_error`, and no target has
  an instruction for them. At `F32` they compute in `F64`, and they were tested
  on every argument.
- **A float's exponent** gets a range too, because float code tests it. Barb
  can then remove the paths of `sin` and of `product_error` that can't be
  taken.
