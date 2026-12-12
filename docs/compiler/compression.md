# Compression

This note owns what writing checksums, DEFLATE, gzip and PNG in Faun found.
The libraries are `crc`, `flate`, `gzip` and `png` under
`examples/libraries/`. They are a large, exactly specified
workload of bit-level work on `U8` and `U32`, big byte buffers and random
access into a window, with outside programs as oracles.

The note lists what is still open and the lessons that last.
[`eval/ratchet/standings.md`](../../eval/ratchet/standings.md) has the current
measurements, and [`eval/ratchet/FINDINGS.md`](../../eval/ratchet/FINDINGS.md) has what
the optimizer tried and what it cost.

## The libraries are written the natural way

A position is a `Nat`, a table is a constant, a symbol is a tag, and a row's
pixels are a fold over its columns. Fixed widths stay only where the format
is fixed-width: a CRC register, a checksum, a byte.

Where the natural spelling runs slowly, the compiler has a bug to fix, and
the library is not bent around it. A workaround in a library hides the bug
from every measurement, and every other program that writes the natural
form still pays for it. Each such bug has a probe in [`eval/probes/`](../../eval/probes):
one program is the natural spelling and its twin is the workaround. The
standings give each probe's cost over its twin.

## Open findings

Each was checked against `main` on 2026-12-07.

### A natural that no guard bounds is not a word

A natural in a hot loop costs several times a word when the compiler cannot
bound it. Range analysis makes a position a word when a guard compares it
with a bound, so `bit / 8` is a shift. Two cases remain:

- An accumulator that no guard bounds stays a tagged natural with an
  overflow test. Deflate's bit writer stores fewer than eight bits in a
  `Nat`, and costs more than its `U64` twin (probe `writer`).
- A position compared with a multiple of a list's length is not fully
  narrowed (probe `position`).

### A walk that takes one element a step is not unrolled

Adler-32 written a byte at a time runs more instructions than the same
walk unrolled by hand with a list pattern of eight elements (probe
`adler`). A pattern of eight tests the list's length once for eight bytes.
The compiler could unroll the one-element walk the same way.

CRC-32 keeps slicing-by-8. Its eight tables are another algorithm, which no
compiler derives from the byte-at-a-time one.

### A list literal that is only compared still costs

Comparing a key with a list literal of one element builds no list, but
it runs more instructions than matching the key's one element and
comparing that (probe `key`).

### Nothing compares bytes several at a time

Deflate finds a match by comparing bytes from two places until they differ,
up to 258 of them. zlib compares a word or two at a time. Faun has no way to
read a word from a list at an offset, and no standard function for the
length of the prefix two positions share, so `flate` compares one byte a
step. Either function would serve the search, CRC-32's eight reads
a step, and the unfiltering of PNG rows.

### A read that cannot miss still returns a `Result`

A lookup in a list returns a `Result`, so a read at an index the program
knows is in range still supplies a fallback. `flate` writes one at every
table read. The generated code does not pay for it. The source does.

### A row of tags cannot include another alias

`png` returns its own failures and every failure inflate can return. A
row cannot spread an alias, as a record spreads another record. Listing
inflate's tags by hand is a copy that drifts when inflate gains a tag.

`png` wraps inflate's failures in one tag instead, which the
[tags note](../language/values/tags.md) recommends for keeping provenance. Here it also separates the two libraries'
`Truncated` and `ChecksumMismatch`: an Adler-32 mismatch is not a chunk's
CRC-32 mismatch.

### There is no smallest-by-key

Choosing the PNG filter with the smallest score is the smallest of a list
of tuples of a score and a filter. That is correct only because tuples
compare in order, with ties going to the lower filter as libpng's do. A
list sorts by a key but has no smallest by a key.

### A test of binary output is tied to x86-64 Linux

The interpreter's test runner returns standard output as a `Str`, so a
program that writes bytes cannot be checked through it. The gzip and PNG
tests build their examples with `faun build` and run them, which limits
those tests to x86-64 Linux.

### A program that deflates is large

The gzip and PNG workloads are about ten times the size of their C twins
on x86-64, where the CRC-32 workload is small. Most of the code is inlined
into a few definitions, so the inliner's budget is the place to look.

### The libraries run several times C's instructions

The standings give gzip, inflate and png against their C twins. A profile of
inflate is mostly one function, the loop that decodes symbols. What the
optimizer tried on these loops is in
[`eval/ratchet/FINDINGS.md`](../../eval/ratchet/FINDINGS.md).

## Lessons

### Costs to know

- **Random access into a list is constant time**, so a DEFLATE window is a
  list indexed directly.
- **`drop` and `take` are views.** A slice passed to a checksum costs the
  same at 10 elements as at 100,000.
- **A list that nothing else reads is written in place.** Appending to the
  output, a `put` into a table, and an Adam7 scatter of pixels into a list
  of zeros each cost about what a sequential write does. A match is copied
  by joining the output with a view of itself, so no function for
  extending a list from itself is needed.
- **A `Result` or a tuple returned once a symbol costs nothing.** Writing
  the decode by hand without them changed 1.10 s to 1.09 s, so the clean
  form stays.
- **Walking lists side by side beats reading them by index.** The PNG
  filter walks the row, the row one pixel on, the row above and the row
  above one pixel on, as four list patterns. A pattern reads its head with
  no `Result` and no index to compute, and each cursor is a `drop`, which
  costs nothing. This halved filtering time against indexed reads. A walk
  that reads the output it is growing, as unfiltering does, cannot do this.
- **Choose once a row, not once a byte.** Matching the filter type once a
  row, with a walk for each filter that reads only what it uses, took PNG
  unfiltering from 0.77 s to 0.31 s on one image.
- **A fixed cost per call shows in tests.** Deflate filled two tables of
  32,768 entries for every stream, so compressing one byte took 5 million
  instructions and the expectations ran out of the interpreter's budget.
  The tables are sized to the input.

### Testing

- **A compressor's tests need a size oracle, not only a round trip.** A
  hash's mask bound tighter than its xors and masked only the last term.
  Every lookup missed, and the output still read back at 1.9 times zlib's
  size. The deflate test compares every output's size with zlib's. That
  mix of operators without parentheses is now rejected
  ([operators](../language/forms/operators.md)).
- **Byte fixtures need an `.ignore`.** `just format` ends every text file
  with a newline, and a fixture of bytes that reads as text is changed by
  it.
- **`faun build --symbols` makes `perf` usable.** It names every function
  and chains frames, so `perf record -g` reads a Faun program as it reads
  C. The profile is coarse after inlining.

### What reads well

- **A chunk's type is a string.** Four ASCII bytes are read with
  `Str.from_ascii` and matched against `"IHDR"`, as the specification names
  them.
- **A clause's head matches a record's fields against literals**, which
  keeps each fast path to one line.
- **A declared type over a record keeps a rule.** gzip's `Header` and PNG's
  `Image` are exported without their constructors. A caller builds one only
  through functions that check it, so encoding has nothing to reject.
- **Paeth's predictor stays in `Nat`.** Each of its three distances is
  written without going below zero, so it needs no `Int`.

## Ratchet workloads

The [ratchet](../../eval/RATCHET.md) suite has three compression workloads, `crc32`,
`inflate` and `png`, under `eval/workloads`. The C twin of `inflate` is the
same algorithm, not zlib, so it measures how far the compiler is from C and
not how far the algorithm is from zlib's. The C twin of `png` compresses
with zlib and filters as libpng does, so it measures the library's whole
stack against the C that everyone links. Nothing `png` prints depends on
how deflate chose its matches.

The workloads are written as one would teach them. A workload written
around a slow spelling cannot show the fix for it.

## Related

- [Collections](../language/values/collections.md): `List` and its lookups
- [Numbers](../language/values/numbers.md): the wrapping words
- [Memory](memory.md): buffers written in place
- [Ranges](ranges.md): when a natural is a word
