# Ranges

Barb evaluates what every number in a program can be, so that machine IR
can store a natural known to be small in a word, with no tag to test
([numbers](../language/values/numbers.md#how-a-nat-runs)). The result is a least and
a greatest value for every term, parameter, result and field. This note
owns why the analysis has the shape it has.

## The domain

Every value that a body binds has an interval. A pentagon adds the
relations `x < y` and `x <= y` between values. A bound narrowed on one
side reaches the other through these relations. The Rust constant
`RELATIONAL_DOMAIN` in `crates/barb/src/ranges.rs` can select octagons
for comparison for one release. Octagons also keep `±x ±y <= c`.

A comparison's `Bool` carries the constraint that each of its tags states,
and matching the `Bool` applies it. A match that returns tags carries what
each arm learned, so the `True` of `a < n & b < m` says that both hold. A
call passes its callee the intervals of its arguments and their order.
A definition starts from the join of what every call passes it.

A constructor's field has one interval, which covers every value built into
it. Fields are global and relate to nothing. So a definition calling itself
with a tuple or record it destructures is passed the fields instead, as
parameters of their own, before ranges are read
([why](#why-pass-a-recursion-the-fields-of-its-tuples)).

A signed number is a sign and a natural, and its arithmetic builds each
one from the fields of others. So each family of signed numbers, those
that can flow into one another, is made a type of its own before ranges
are read, with fields of its own
([why](#why-is-each-family-of-signed-numbers-a-type-of-its-own)).

### Bounds derived from the program

- A loop's entry arguments and recursive calls give the bounds of stepped
  parameters. Opposing constant steps can preserve a weighted sum. A
  bound on the sum also holds when each recursive edge can only decrease
  it. A tokenizer moves one byte from remaining input to the current run,
  or consumes a separator and resets the run. Returning a slice proves
  that the separator edge can only shorten the remaining input.
  If an accumulator grows by at least as many bytes as its position
  advances, the buffer length also bounds the position.
- A loop that consumes one item and builds one per call returns the
  counted length, subject to the target's maximum sequence length.
  The result bound follows called definitions and length-preserving
  operations, including into fields that store a built table.
- A total that each step of a walk adds a term to is at most what it
  started as and the walk's count times the most a term can be. A walk
  keeping several totals has each bounded so, by its own terms and
  whatever the others do: a fold of three sums over 20 million bytes ran
  680 million instructions with only the first bounded and runs 260
  million. A total whose terms are another total can pass a word, and
  one that is doubled is not a sum of terms; both are added exactly.
- A remainder by a positive divisor is strictly below it. The divisor
  can be a field, such as the positive capacity of a map, or a parameter
  a walk passes on unchanged whose count is nought when it is, as in a
  fold over `range(n * 8)` taking remainders by `n`: the walk is entered
  only where `n` is past nought. A remainder of a number below every
  divisor is the number. Contracts on
  external results also give bounds on the fields of the particular call.
- A walk over a list `w * h` long that divides each position by `w`
  has a quotient of at most `h` and a remainder below `w`
  ([why](#why-does-a-lists-length-bound-the-split-of-a-position)).
- Two numbers that differ, one of them no greater than the other, are
  strictly ordered. A count stepped by one until `k == end` so stays below
  `end` where it started no greater, as the butterflies of an FFT block
  do from `k` to `k + half`: a call passing a number beside its sum with
  another says the first is no greater. A count stepped by two, or one
  that may start past its end, can miss the end and is not bounded.
- For naturals with `low < high`, the midpoint `(low + high) / 2` is at
  least `low` and below `high`. These are the bounds a binary search needs.
- The argument reader uses `i < count` to prove `i + 1 <= count`. A subtraction
  can also read a chain of additions by constants back to its source, so
  a later guard on the source bounds the earlier shifted operand.
- A successful length check bounds the expression it checked. Barb follows
  that bound back to the operands, just as it does after a comparison.
  If `width * width` fits a list, `width` is at most the integer square root
  of the target's length limit. The multiplication still uses its original
  bounds so an oversized request fails at the check. For `width * height`,
  a height of zero leaves the width unrestricted.

## Floats

A float is a pattern of bits to Barb, so the integer range of a pattern
says little of the number. `float_ranges.rs` bounds each float's magnitude
on its own terms: whether it can be zero, the least and greatest exponent
field of its other finite values, where a subnormal's is the least, and
whether it can be an infinity or the NaN. Signs are not kept. A value has
one such bound as a binary32 and another as a binary64, since nothing
says which a pattern is until an operation reads it. `faun emit barb
--facts` prints the bound of each float operation and float parameter.

- A constant has its own magnitude, and an element of a constant list the
  join of the list's. A pattern that the integer ranges bound, such as a
  natural converted to a float, has the magnitudes of the patterns in
  the range, since patterns of one sign are ordered by magnitude.
- Rounding to nearest is monotone, so each operation bounds its exact
  result by powers of two and rounds the bounds. A difference is at least
  half the greater operand where that is more than twice the other, and
  otherwise zero or a multiple of the smaller unit in the last place. A
  root can be the NaN, as a negative number's is, and a result past the
  greatest finite value an infinity.
- Clearing the sign, or a remainder by a power of two past it, keeps the
  magnitude.
- Matching a comparison of an exponent field, `(bits >> 52) & 0x7ff` or
  binary32's, with a number narrows the float in each arm. So does it
  narrow each pattern the field was read through: the pattern with its
  sign cleared, or the one a match returns where its other arms are
  constants outside the fields, as `to_bits` returns the NaN. A constant
  arm outside what an earlier test proved of the match is not taken
  either, so a second test of a field narrows through `to_bits` too.
- A definition starts from the join of what every call passes it. A
  recognized definition starts from anything, since lowering calls its body
  with operands no call here passes. A small definition is also walked
  where it is called, on the values passed to it
  ([why](#why-walk-a-small-definition-where-it-is-called)).
- A parameter or result that grows more than eight times is taken to be
  anything, which bounds the walks of a recursion that keeps growing a
  float.
- A product's error whose factors are both finite, normal, below `2^996`,
  with exponents summing to between -970 and 1021, or zero, is computed
  exactly by Dekker's product, the range `F64.product_error` tests before
  using it. Lowering then computes it that way with no test where the
  machine has no fused multiply-add, and with the program's own product
  where one is in scope.

### Why pentagons?

Intervals lose every fact that relates two values, and a walk's bound is
such a fact: `i < len`, or a count that falls as another number rises. A
A zone keeps differences with arbitrary constant offsets. The measured
uses of sums came from the structures above. On 145 x86-64 programs,
pentagons with these rules used about 41% fewer solver instructions.

### Why were octagons originally used?

Measured on 98 programs for x86-64. Naturals are the values that machine IR
stores as a natural and not as a word, so fewer is better. Compiling is the
compiler's instructions for all the programs:

| Mode                | Naturals | Compiling |
| ------------------- | -------- | --------- |
| intervals           | 23,842   | 146.8 G   |
| zones               | 22,733   | 171.8 G   |
| octagons in loops   | 22,007   | 158.2 G   |
| octagons everywhere | 21,923   | 167.8 G   |

That zone implementation ran octagon closure and then discarded sums.
Sums removed 810 more naturals at the same cost, including counters. The
engine changes below reduced the compile cost of the old octagon solver.

The solver is generic over its domain and reads a numeric program. The
solver tests can supply such programs directly and exercise each proof.

### Why relate values only in packs?

The matrix of bounds grows with the square of the number of values. A
pack limits closure to values the program relates. Examples include the
two sides of a comparison, a sum and its operands, a list and its length,
and the arguments a recursive call passes as its next parameters. Every
other value is an interval alone.

Packs are small. Of 5,339 definitions compiled, 3,073 have a pack. A
pack's matrix relates 3 values at the median and 24 at most. A pack is
capped at 96 values.

### Why did octagons also cover nonrecursive definitions?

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
where the number is the range's end. So a parameter's bound stops at a
number that the definition tests that parameter against.

Only the tested parameter stops there. With every tested number as a
threshold for every bound, a bound with no test climbed through all of
them, and gzip compiled a tenth slower.

### Why does memory bound a length?

Each element of a sequence takes at least a byte, so no sequence is longer
than the memory a target addresses: 2^47 bytes on x86-64, 2^32 on wasm32
and 2^16 on the 6502. With that bound, a position compared with
`input.len() * 8` is a word. A probe that reads by position ran 19.5
million instructions where it ran 57.7.

The bound holds for a list that fusion never builds, since the fused walk
checks the length the list would have had and exits with status 2 where it
is too long ([computation](../language/computation.md#why-strict-rather-than-lazy)).

### Why copy a counted walk?

A walk that counts one number down while it counts another up bounds the
second by the first. Where the count comes from outside the program, as `n`
parsed from an argument does, nothing bounds it, and `i * 7919 % 251` is a
natural product and remainder at every step. Built as a list,
`List.range(n).map(f)` had the list's length to bound `i`. Fused into one
walk, the list and its bound are gone.

So the compiler copies each innermost such walk. A call from outside tests
whether the numbers it passes are at most half a word. Where they are, the
copy runs, and analysis bounds everything it counts. Where they are not,
the original runs. Half a word is the limit so that the product of two
counted numbers still fits a word. A count can also step by a number the
walk passes on unchanged, as a sieve strikes every `p`th bit up to a
limit: the call tests the step with the count, so their sum fits a word.
The sieve ran 190 million instructions on x86-64 and runs 55. A walk that reads a sequence counts
positions in it, which the length already bounds, and is not copied.

A fused walk that stands for a list already tests its count once, where it
starts, against the longest list the target holds: `faun.as_length` leaves
with status 2 past it, as allocating the list would have. That bounds the
count to a word on every target, and what the count was worked out from
with it: past a test of `n * 8`, `n` is at most an eighth of the longest
list. It does not bound the count to half a word, so the copy still pays
for products. A count already known to be within the longest list is not
tested, and one a word holds is tested as a word. A walk that builds a
list by counting down, as `List.repeat` does, is tested where it is
called, not in a definition of its own, so the caller knows past the call
that the count fits the longest list. A hash table built with lists of
`cap` elements keeps `cap` beside them, and every probe masked by
`cap - 1` is then a word: hbench's hashmap ran 191 million instructions
and runs 123. A walk counting a number down that stands for no list, plain recursion on an argument, has no such
test to lean on, since no list would have run out of memory.

Until the test bounded counts on wasm32 and the 6502, they were left
unbounded there, since a product of two bounded counts could need several
words where a small natural needs one. Three things made the bound pay: a
term of a sum is worked out at its own width rather than the sum's; a
division of several words whose high words are clear divides the low word
alone; and a loop dividing so still makes room for its list before it
starts. With them, the 6502 ran the probe `strkeep` in 7.2 million cycles
where it ran 12.9, and wasm32 ran `raggrow` in half the fuel.

The walk family's fold, sum and pattern ran 19.0 million instructions on
x86-64 and run 4.7. On the 6502 they ran 9.05 million cycles and run 2.86.

The cost is code size. On the 6502 narrow arithmetic is inline code where a
natural's is a call, and a copy can be a tenth of a small program. So the
6502 copies only a walk of numbers alone.

### Why pass a recursion the fields of its tuples?

A fold carrying a position beside its sum, `xs.fold((0, 0), |(i, sum), x|
(i + 1, ...))`, steps `i` inside a pair. The pair's first field covers every
pair of that type built anywhere, so `i` had no bound, and the probe
`weighted-fold` ran 7.1 million instructions on x86-64 where its twin,
passing `i` as a parameter, ran 2.7. Passed its fields, the walk's position
is a parameter related to the list it walks, and the probe runs 2.7.

Relating fields in the solver would have kept a slot per value rather than
per type. Machine IR already passes a tuple as its fields, so the copy
taking them costs nothing below Barb. A definition that only passes its
tuple on is not copied, since no bound comes of it, and neither is one
whose tuple holds no natural: SHA-256's eight words ran 2.4% slower
unpacked.

### Why does a list's length bound the split of a position?

An image kept as one list is walked beside its positions, and each
position is split into a column and a row: `pixels.enumerate()` with
`(x, y) = (i % n, i / n)`. The position is below the list's length, which
memory alone bounds, so `x` and `y` were as wide as an address and
`y / 8 * width` was a natural product. The bilateral grid ran 5.3 times
C's instructions and runs 3.0.

The walk steps the position up as it steps the list down, so their sum
never grows. Where every caller passes a list `w * h` long beside `w`,
with the position starting at `s`, the sum is at most `w * h + s`. Then
the position divided by `w` is at most `h + s`. Where `w` is zero the
sum is at most `s`, so a step with more than that left has `w` past
zero, and its remainder is below `w`. A walk counting down from the
length, as a map in place does, is bounded the same way.

The length is a product where the list was built so: a walk that appends
one element for each of `w * h`, which may return the list beside other
state, or a list as long as another. The extents pass follows that
through calls and records, and says at each call of such a walk which
argument is a product and which its factor. The copy of a counted walk
is called through a definition that chooses it, so the product has to
cross that call too.

### Why bound a float by exponent fields?

The float routines test exponent fields, as `sin` does to choose a path,
and the ranges where a float algorithm is exact, such as Dekker's product,
are stated in exponents. An interval of values would keep signs, which
neither reads, and would round each end of each bound.

### Why walk a small definition where it is called?

A test through a helper narrows nothing where the helper stays a call,
since the field it returns is the helper's result, not the caller's
float. The `sin` benchmark tests `|x| < 2^-26` through a shift that Barb
leaves as a call. Joined at the helper, the argument of `sine_moderate`
could be zero. Walked where it is called, the test bounds it to `2^-26`.

### Why is each family of signed numbers a type of its own?

`Int` is `Pos(Nat)` or `NegSucc(Nat)`. A sum reads its operands' fields and
builds its result into the same two, so one interval for each field covered
every sum and product in the program and settled on anything. No `Int` had
a bound in 68 of 69 benchmark programs, and the difference of two bytes was
a test of two tags and a subtraction of naturals.

A value's type decides which fields it reads and builds. So where every
constructor of a type holds naturals alone, Barb renames the type apart
before ranges are read: values that can meet, in a match's result, a
parameter or a field, keep one name, and values that cannot get two. The
analysis and Machine IR are as they were. They find more types, each
bounded by what is built into it, and a signed number whose operands are
bounded is a tag and a word. On x86-64 the benchmark `camera-pipe` ran
96.6 billion instructions and runs 78.4, and `records` ran 9.5 billion and
runs 7.2. The solver already follows a value's fields through a body, but
Machine IR lays a type out once, from the one interval of each field. A
bound for each value would have needed a layout for each value.

A definition is not copied for the families it is passed, as it is for
lists. Every call's numbers join in one family for each parameter, as
every call's naturals join in one interval. Copies would need to know
which families have the same layout, which costs a solve of the whole
program before the real one, 7 to 10% of compile time where it ran.

A number read from input has no bound, nor has one a loop grows, nor
anything in a family with either. Every number kept in one field of a
recursive type is one family, as every element of a `List(Int)` is.

### When can a caller choose one arm of a shared definition?

A byte and an arbitrary natural can both reach `F32.round_of_nat`. Their
join tells the definition little. At the call passing the byte, however,
the argument is below `2^23`, so the exact conversion suffices.

After layout splitting, Barb looks for shared, nonrecursive definitions
that branch on a natural comparison. When there are candidates, Barb
uses the same widening algorithm as field layout to find conservative
intervals. Once they settle, it revisits just the callers of candidates
to record their arguments. Skipping narrowing can miss a chance to
inline when an interval is too wide.

If a call decides a comparison that the joined arguments leave open,
Barb copies the selected arm when it is straight-line code within the
inline budget. Arguments have already been evaluated. Recursive
definitions stay intact so lowering can still recognize their loops.
The usual relational analysis then runs on the resulting program.

### Why are there two other analyses of numbers?

Each answers a different question. Barb's affine summaries say what an
index is in terms of other values, for addressing. Machine IR's guard
analysis reads comparisons of machine values, which no Barb term names one
for one.

Where Barb bounds a `Nat`, lowering reads it as a number of that range and
never asks whether it is an object. Where only a comparison made below Barb
bounds one, such as a divisor compared with the most a word division takes,
Machine IR's guarded naturals pass reads it as a number in the arm where
the comparison held, as long as the bound is below half a word.

The guard analysis also tells a target which divisors cannot be zero where
they divide: one an enclosing arm tested against zero, as Euclid's loop
does, or a loop parameter that starts and is passed on only as such a
number. A division by zero is total in machine IR, and x86-64's `div`
faults on it, so x86-64 tests the divisor first only where it may be zero.

## History

- **2026-12-20:** a type of its own for each family of signed numbers.
- **2026-12-14:** magnitudes of floats.
- **2026-12-14:** a product's error split exactly where both factors are proven in range.
- **2026-12-09:** pentagons and bounds derived from recursive edges,
  counted results, remainders and midpoints became the default.
- **2026-11-18:** octagons in packs replaced an interval analysis that had
  a special case for each relation and a limit of 32 rounds.

## Related

- [Numbers](../language/values/numbers.md): `Nat`, and how one is stored in a word
- [Barb](barb.md): the tier the analysis runs in
- [Memory](memory.md#open-questions): compiling a definition once per way
  its arguments are shared, as ranges could be
