# Compression

This note owns what writing checksums, DEFLATE, gzip and PNG in Faun found.
The libraries are `crc`, `flate`, `gzip` and `png` under
`crates/frontend/examples/libraries/`. They are a large, exactly specified
workload of bit-level work on `U8` and `U32`, big byte buffers and random
access into a window, with outside programs as oracles.

The note lists what is still open and the lessons that last.
[`ratchet/standings.md`](../ratchet/standings.md) has the current
measurements, and [`ratchet/FINDINGS.md`](../ratchet/FINDINGS.md) has what
the optimizer tried and what it cost.

## The libraries are written the natural way

A position is a `Nat`, a table is a constant, a symbol is a tag, and a row's
pixels are a fold over its columns. Fixed widths stay only where the format
is fixed-width: a CRC register, a checksum, a byte.

Where the natural spelling runs slowly, the compiler has a bug to fix, and
the library is not bent around it. A workaround in a library hides the bug
from every measurement, and every other program that writes the natural
form still pays for it. Each such bug has a probe in [`probes/`](../probes):
`main.fn` is the natural program and `twin.fn` is the workaround. The
standings give each probe's cost over its twin.

## Open findings

Each was checked against `main` on 2026-12-07.

### A natural that no guard bounds is not a word

A natural in a hot loop costs several times a word when the compiler cannot
bound it. Range analysis makes a position a word when a guard compares it
with a bound, so `bit / 8` is a shift. Two cases remain:

- An accumulator that no guard bounds stays a tagged natural with an
  overflow test. Deflate's bit writer stores fewer than eight bits in a
  `Nat`. The probe `writer` runs 1.4 times its `U64` twin's instructions.
- A position compared with `input.len() * 8` is not fully narrowed. The
  probe `position` runs 1.1 times its twin's.

### A walk that takes one element a step is not unrolled

Adler-32 written a byte at a time runs 1.2 times the instructions of the
same walk unrolled by hand with a list pattern of eight elements (probe
`adler`). A pattern of eight tests the list's length once for eight bytes.
The compiler could unroll the one-element walk the same way.

CRC-32 keeps slicing-by-8. Its eight tables are another algorithm, which no
compiler derives from the byte-at-a-time one.

### A list literal that is only compared still costs

`key == [sample]` no longer builds a list, but it runs 1.3 times the
instructions of matching the key's elements,
`key is ([k] then k == sample, _ then False)` (probe `key`).

### Nothing compares bytes several at a time

Deflate finds a match by comparing bytes from two places until they differ,
up to 258 of them. zlib compares a word or two at a time. Faun has no way to
read a word from a list at an offset, and no standard
`common_prefix_len(list, a, b)`, so `matching` in `deflate.fn` compares one
byte a step. Either function would serve the search, CRC-32's eight reads
a step, and the unfiltering of PNG rows.

### A read that cannot miss still returns a `Result`

`List.get` returns a `Result`, so a read at an index the program knows is in
range is written `.ok_or(0)`. `flate` writes it 22 times. The generated code
does not pay for it. The source does.

### A row of tags cannot include another alias

`png.fn` returns its own failures and every failure inflate can return. A
row cannot spread an alias: `[NotPng, *InflateError]` is rejected with
"expected `]`". Listing inflate's tags by hand is a copy that drifts when
inflate gains a tag. A record already spreads, `{x: 1, *r}`.

`png.fn` wraps inflate's failures in one tag instead,
`.map_err(BadImageData)?`, which the [tags note](values/tags.md) recommends
for keeping provenance. Here it also separates the two libraries'
`Truncated` and `ChecksumMismatch`: an Adler-32 mismatch is not a chunk's
CRC-32 mismatch.

### There is no smallest-by-key

Choosing the PNG filter with the smallest score is `min` over
`(score, filter)` tuples. That is correct only because tuples compare in
order, with ties going to the lower filter as libpng's do. `List` has
`sort_on` but no `min_on`.

### A test of binary output is tied to x86-64 Linux

The interpreter's test runner returns standard output as a `Str`, so a
program that writes bytes cannot be checked through it. The gzip and PNG
tests build their examples with `faun build` and run them, which limits
those tests to x86-64 Linux.

### A program that deflates is large

The gzip workload is 139 KB and the PNG workload 242 KB on x86-64, about ten
times their C twins, where the CRC-32 workload is 7 KB. Most of the code is
inlined into a few definitions, so the inliner's budget is the place to
look.

### The libraries run three to four times C's instructions

The standings give gzip, inflate and png against their C twins. A profile of
inflate is one function, `codes`, at over 60% of the time. What the
optimizer tried on these loops is in
[`ratchet/FINDINGS.md`](../ratchet/FINDINGS.md).

## Lessons

### Costs to know

- **Random access into a list is constant time**, so a DEFLATE window is a
  list indexed directly.
- **`drop` and `take` are views.** A slice passed to a checksum costs the
  same at 10 elements as at 100,000.
- **A list that nothing else reads is written in place.** Appending to the
  output, a `put` into a table, and an Adam7 scatter of pixels into a list
  of zeros each cost about what a sequential write does. A match is copied
  by `out.concat(out.drop(from).take(length))`, so no `extend_from` is
  needed.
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
  hash masked as `a ^ b ^ c & 32767` masked only `c`, every lookup missed,
  and the output still read back at 1.9 times zlib's size. The deflate test
  holds every output to within 2% of zlib's size. `^` beside `&` without
  parentheses is rejected since then
  ([operators](forms/operators.md)).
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
- **A clause's head matches a record's fields against literals**,
  `straight_pixels(raw, _, _, {colour: 6, depth: 8, *})`, which keeps each
  fast path to one line.
- **A declared type over a record keeps a rule.** gzip's `Header` and PNG's
  `Image` are exported without their constructors. A caller builds one only
  through functions that check it, so encoding has nothing to reject. A
  method may share its field's name, `name(Header({name, *})) -> name`.
- **Paeth's predictor stays in `Nat`.** Each of its three distances is
  written without going below zero, so it needs no `Int`.

## Ratchet workloads

The [ratchet](../RATCHET.md) suite has three compression workloads, `crc32`,
`inflate` and `png`, under `eval/workloads`. The C twin of `inflate` is the
same algorithm, not zlib, so it measures how far the compiler is from C and
not how far the algorithm is from zlib's. The C twin of `png` compresses
with zlib and filters as libpng does, so it measures the library's whole
stack against the C that everyone links. Nothing `png` prints depends on
how deflate chose its matches.

The workloads are written as one would teach them. A workload written
around a slow spelling cannot show the fix for it.

## Related

- [Collections](values/collections.md): `List` and its lookups
- [Numbers](values/numbers.md): the wrapping words
- [Memory](machine/memory.md): buffers written in place
- [Ranges](machine/ranges.md): when a natural is a word
