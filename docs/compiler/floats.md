# Floats in the compiler

This note owns how `F32` and `F64` run: which operations become a machine
instruction on which target, what the others cost, and why floats are
defined in Faun source. What each operation returns is in
[floats](../language/values/floats.md).

## How floats run

`F32` and `F64` are Faun source under `std/float/`. Each operation unpacks
its operands, computes the exact result on unbounded naturals, and rounds
once. `fma` is the exception: it computes on 64-bit words as musl's `fma`
does, with the exact product in two words and a sticky bit for what an
alignment drops, and rounds once.

Barb recognizes `add`, `sub`, `mul`, `div`, `sqrt` and `fma` at each
float's type, and `F64.product_error`, by a fingerprint of their code, checked against a table that
`just bless` writes. `round_of_nat` below `2^64` (`2^32` for `F32`) is written
with them, so it needs no entry. x86-64, AArch64 and wasm32 emit the machine's instruction for a
recognized call, and constant folding uses the compiler's host arithmetic.
`round_even`, `floor`, `ceil` and `trunc` are recognized the same way. Only
x86-64 from x86-64-v2 emits an instruction for them so far, `roundsd` or
`roundss`, which SSE4.1 adds; every other target runs their definitions.
ARMv6-M and the 6502 run the definitions, as does every unrecognized
operation: `of_decimal`, the other conversions and the text. Each of those
costs thousands of instructions, except reading a short decimal, as below.
No conversion between `F32` and `F64` is
recognized, though x86-64, AArch64 and wasm32 have an instruction for each:
every target runs the definition, which rounds once on naturals, so the
result is the same bits everywhere.

`cmp` and `<` are the total order, which `cmp` defines by each pattern's
rank. Machine simplification reads the rank back as tests of the patterns.
Where the target compares floats of the format itself (x86-64 and AArch64,
and wasm32 for `F32`, whose word holds no `F64`), it compares the floats
first. Two numbers that are ordered and unequal are in the same order
numerically, so two comparisons that each exclude one way decide them,
and only two numerically equal values, which include the two zeros, or a
NaN read the patterns. Below a constant other than `0.0` is numerically
below it, one comparison. Below `0.0` is the negative numbers, `-0.0`
among them, which are one interval of patterns, so it stays a test of the
pattern: a float comparison would need a second test for the zeros, and
on x86-64 it runs on the adder, where it held up a loop of sums it was
written into. A value whose pattern an earlier test proved nonnegative or
NaN is still tested by its pattern, which takes one comparison either way.

Machine IR rewrites two recognized operations by a constant, on every
target that has their instructions. A product by two is the value added to
itself. A quotient by a power of two is the product by its reciprocal,
where both are normal: the reciprocal is then exact, so the two round the
same number and return the same bits for every dividend, and a multiply
costs a fraction of a divide. Any other divisor, `10.0` or `2^1023`, stays
a division. Barb names an operation only by the definition that computes
it, so the rule is machine IR's, the first tier where a float operation is
an operation.

x86-64 reads an operand of a sum, difference, product, quotient, square
root or comparison from memory where a load wrote it for that operation
alone: `mulsd 24(%rax,%rcx,8), %xmm0` in place of a load and a multiply.
The rule is the target's, applied as the instruction is written, when the
registers are known. Between the load and the operation nothing may write
memory, since the operation then reads later than the load did, and a
register of the address may only have had a constant added, which the
displacement takes back. A sum or a product may read either operand so.
The left one takes the VEX form, from x86-64-v3, since the result is
otherwise the left operand's register.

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

`from_str` and `from_utf8` parse a text to its digits and a power of ten,
whatever the float, and each float rounds that. Digits below `2^53` and a
power of ten up to `10^22` are both exact as an `F64`, as are digits below
`2^24` and a power up to `10^10` as an `F32`, so one multiplication or
division of the two is the nearest value: Clinger's fast path. The parser
sums such digits in a word. On x86-64, reading `-23.75` from bytes and adding
it to a sum costs about 340 instructions and no arithmetic on naturals, where
rounding it on naturals cost about 2,740. Any other text is rounded on
naturals, as is every numeral, since `of_decimal` is evaluated when a program
is compiled. A target that runs the definitions runs the fast path's
conversion and division from theirs. That costs about twice what rounding
the text on naturals does, and adds the definitions to an image that had no
other float arithmetic.

A stale table recognizes nothing, and a program is only slower for it. The
expectations in `examples/floats/` run twice, once compiled for the machine
and once on the definitions alone, and must agree. The test suite also runs
them with every float operation run from its definition, since a target
with float instructions otherwise never runs that code.

## Rationale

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
for ten operations at two types and `product_error` at `F64`. The
frontend once named the first five by hand. Matching the code means a frontend bug cannot make Barb treat
anything else as a float operation.

The cost is speed wherever recognition does not reach: an unrecognized
operation costs thousands of instructions, and ARMv6-M and the
6502 emit an instruction for none. With every operation in its loop recognized, n-body's
x86-64 code uses `addsd`, `mulsd`, `divsd` and `sqrtsd`.

### Where do `sin` and `cos` come from?

No target has a usable instruction: SSE2, AArch64 and wasm have none, and
x87's `fsin` reduces with a 66-bit pi. The code is a port of CORE-MATH's
`sin` and `cos` (MIT), which proved correct rounding for every input: a
fast path with an error bound, and an exact path when the bound cannot
decide the rounding. The port is checked bit for bit against CORE-MATH
over its worst cases. CORE-MATH's exact products, `fma(a, b, -a * b)`, are
`product_error`.

### Why not canonicalize the NaN after each operation?

Every operation would pay a compare and a blend. Reading every NaN as one
in the three methods that read a pattern costs nothing per operation and
makes the same bits unobservable
([one NaN](../language/values/floats.md#one-nan)).

## History

- **2026-12-20:** every text read as a float was rounded on naturals. A
  short decimal came to take Clinger's fast path.
- **2026-12-18:** this note's sections were part of
  [floats](../language/values/floats.md), which now keeps only what a
  program can observe.

## Related

- [Floats](../language/values/floats.md): the contract the recognized
  routines stand for
- [Barb](barb.md): how a recognized call is found
- [Architecture](architecture.md): how a recognized call reaches a target's
  instruction
