# Ranges

Barb evaluates what every number in a program can be, so that machine IR
can store a natural known to be small in a word, with no tag to test
([numbers](../values/numbers.md#how-a-nat-runs)). The result is a least and
a greatest value for every term, parameter, result and field. This note
owns why the analysis has the shape it has. The code is in
`crates/barb/src`.

## The domain

Every value that a body binds has an interval. Some values have more: a
constraint of the form `±x ±y <= c` between two of them, which is an
octagon (Miné, 2006). `i < len` is `i - len <= -1`. `bit + 9 <= total` is
`bit - total <= -9`. A count beside the list it walks keeps `count + rest
<= C`. A bound learned later on one side reaches the other through the
constraint, once the octagon is closed (Bagnara, Hill and Zaffanella,
2008).

A comparison's `Bool` carries the constraint that each of its tags states,
and matching the `Bool` applies it. A match that returns tags carries what
each arm learned, so the `True` of `a < n & b < m` says that both hold. A
sum states the difference between itself and each operand. A call passes
its callee the intervals of its arguments and the constraints between them,
and a definition starts from what every call passes it, joined.

A constructor's field has one interval, which covers every value built into
it. Fields are global and relate to nothing.

## Rationale

### Why octagons, and not intervals or zones?

Intervals lose every fact that relates two values, and a walk's bound is
such a fact: `i < len`, or a count that falls as another number rises. A
zone keeps differences, `x - y <= c`, and an octagon keeps sums as well.

Measured on 98 programs for x86-64. Naturals are the values that machine IR
stores as a natural and not as a word, so fewer is better. Compiling is the
compiler's instructions for all the programs:

| Mode                | Naturals | Compiling |
| ------------------- | -------- | --------- |
| intervals           | 23,842   | 146.8 G   |
| zones               | 22,733   | 171.8 G   |
| octagons in loops   | 22,007   | 158.2 G   |
| octagons everywhere | 21,923   | 167.8 G   |

A zone costs what an octagon does, because it is one whose sums are
forgotten after every step. Sums remove 810 more naturals at the same cost,
the counters among them. The cost accepted against intervals is about a
seventh more compile time in this table, which the engine below reduced.

The solver is generic over its domain, and reads a numeric program that
contains nothing of Barb. So the tests write numeric programs by hand,
solve each with intervals, zones and octagons, and check that octagons
prove at least what the others do.

### Why relate values only in packs?

An octagon over `n` values is a matrix of `2n` by `2n` bounds, and closing
it is the largest cost of the analysis. So a value is related only where
the program relates it: the two sides of a comparison, a sum and its
operands, a step and what it steps, a list and its length, and the numbers
that a recursive call passes with the parameters they become. Each such
group is a pack with one octagon. Every other value is an interval alone.

Packs are small. Of 5,339 definitions compiled, 3,073 have a pack. A
pack's matrix relates 3 values at the median and 24 at most. A pack is
capped at 96 values.

### Why octagons in every definition, and not only in loops?

Keeping octagons only in definitions that iterate costs less. It also makes
a cliff of where a guard is written: the same `bit + 9 <= total` bounds
`bit` inside a recursion and is lost one helper away. 485 ranges came out
wider that way, 84 naturals on x86-64 and 1,003 on wasm32. Performance
should not depend on how a program is spelled, so there is one mode.

The cost is most where software float routines relate dozens of values in
one pack, as in n-body, mandelbrot and spectral-norm.

### Why is a recursion iterated before its callers are walked again?

The engine walks definitions callees first, and walks a definition again
when a value it reads grows. At first, each step of a recursion's climb to
its bound walked everything that reads the recursion's result again. A
climb of twenty steps in a float routine's helper walked the float routines
twenty times, and n-body compiled in about twice the instructions.

So a recursion is iterated where the engine meets it, until it settles, and
only a call that reads its callee's result waits on that callee. n-body
settles in 11 sweeps where it took 29. Over 94 programs the analysis takes
25.8 billion instructions where it took 37.3. A few programs with large
recursions, such as `png`'s deflate, take about a tenth more.

### Why widen to thresholds, and not stop after a number of rounds?

An earlier analysis iterated 32 times and then forgot everything it had
learned. A bound that is still growing is instead widened to the next
threshold, and only that bound: a machine width, the greatest length a
sequence can have, or one less than a divisor that the program names. Every
value has finitely many thresholds to pass, so the analysis settles with no
round limit. A narrowing pass then recovers some of what widening lost.

A result is widened only after the parameters of its recursion have stopped
growing. The result grows as they do, so widening the parameters first
bounds it. Widening both at once lost the bound of a count beside a list of
at most ten elements.

### Why does a parameter stop at a number it is tested against?

A count stepped up to 48 and stopped by a clause for 48 is 47 at most
inside the step. A bound that had already been widened past 48 could never
show this, because a test for not being a number narrows a range only
where the number is the range's end. So a
parameter's bound stops at a number that the definition tests that
parameter against.

Only the tested parameter stops there. With every tested number as a
threshold for every bound, a bound with no test climbed through all of
them, and gzip compiled a tenth slower.

### Why does memory bound a length?

Each element of a sequence takes at least a byte, so no sequence is longer
than the memory a target addresses: 2^47 bytes on x86-64, 2^32 on wasm32
and 2^16 on the 6502. With that bound, a position compared with
`input.len() * 8` is a word. A probe that reads by position ran 19.5
million instructions where it ran 57.7.

### Why copy a counted walk?

A walk that counts one number down while it counts another up bounds the
second by the first. Where the count comes from outside the program, as `n`
parsed from an argument does, nothing bounds it, and `i * 7919 % 251` is a
natural product and remainder at every step. Built as a list,
`List.range(n).map(f)` had the list's length to bound `i`. Fused into one
walk, the list and its bound are gone.

So lowering copies each innermost such walk. A call from outside tests
whether the numbers it passes are at most half a word. Where they are, the
copy runs, and analysis bounds everything it counts. Where they are not,
the original runs. Half a word is the limit so that the product of two
counted numbers still fits a word. A walk that reads a sequence counts
positions in it, which the length already bounds, and is not copied.

The walk family's fold, sum and pattern ran 19.0 million instructions on
x86-64 and run 4.7. On the 6502 they ran 9.05 million cycles and run 2.86.

The cost is code size. On the 6502 narrow arithmetic is inline code where a
natural's is a call, and a copy can be a tenth of a small program. So the
6502 copies only a walk of numbers alone.

### Why are there two other analyses of numbers?

Each answers a different question. Barb's affine summaries say what an
index is in terms of other values, for addressing. Machine IR's guard
analysis reads comparisons of machine values, which no Barb term names one
for one.

## History

- **2026-11-18:** octagons in packs replaced an interval analysis that had
  a special case for each relation and a limit of 32 rounds.

## Related

- [Numbers](../values/numbers.md): `Nat`, and how one is stored in a word
- [Barb](barb.md): the tier the analysis runs in
- [Specializing by ownership](../ownership-specialization.md): one fact per
  definition, as ranges are
