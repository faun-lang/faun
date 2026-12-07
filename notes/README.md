# Notes

These notes explain what Faun programs mean, why the language is shaped the
way it is, and how the compiler turns meaning into machine work. Each topic
has one owning note, which states what is true today and returns the
questions a newcomer would ask: why this, and why not the alternatives.

The organizing idea is in the [README](../README.md): see how far a small
set of mechanisms goes toward C-like speed, Python-like concision and
Rust-like safety. Most rationale here is an argument that some mechanism is
not needed.

Every `` ```ruby `` example in these notes and the READMEs is run as a
program by the `docs` test, so what a note shows is what holds today. An
example that is not a whole program, an excerpt or rejected or historical
syntax shown on purpose, marks its fence `` ```ruby ignore ``.

## Reading map

### The model

- [Computation](computation.md): strict, pure evaluation; unneeded work may
  be left out; termination is not checked
- [Iteration](iteration.md): walks as recursion and folds, why there are no
  loops, and how both ways measured
- [Totality](totality.md): what requiring every call to come back makes
  simple and hard, the designs in between, and why Faun dropped it
- [Types](types.md): inference, rows, `where` bounds, aliases and
  monomorphization
- [Dependent types](dependent-types.md): why Faun leaves them out
- [Indexed types](indexed-types.md): types that carry a length or a tag,
  between Faun's types and dependent ones, left open
- [Concurrency](concurrency.md): pure work on other cores, workers and
  interrupts, with nothing shared between them, left open
- [Anti-features](anti-features.md): everything left out, each linked to its
  owner

### `values/`: what exists

- [Numbers](values/numbers.md): contextual numerals, arbitrary-precision
  `Nat`, wrapping words, division by zero
- [Floats](values/floats.md): the `F32` and `F64` contract
- [Strings](values/strings.md): UTF-8 bytes, splices and escapes
- [Tags](values/tags.md): nominal and structural variants, and rows
- [Records](values/records.md): structural records, update, builders
- [Tuples](values/tuples.md): positional products
- [Collections](values/collections.md): lists, maps, sets and hashing
- [Functions](values/functions.md): clauses, values, lambdas, second-class
  callbacks

### `forms/`: how programs are written

- [Syntax](forms/syntax.md): goals of the grammar, and commas
- [Pattern matching](forms/pattern-matching.md): clauses, `is`, arms,
  leaving lines and coverage
- [Methods](forms/methods.md): type blocks, derived members and visibility
- [Operators](forms/operators.md): operators as methods, one `cmp`,
  shifts, and precedence: what other languages do, the designs considered,
  and why `^` and the shifts take parentheses
- [Modules](forms/modules.md): imports, exports, packages, and `expect`
  for tests and a definition's examples
- [Naming](forms/naming.md): conversions, questions, fallbacks, errors and
  where a library's names live
- [Effects](forms/effects.md): `!` calls, `Host`, capabilities and linear
  resources
- [Debugging](forms/debugging.md): `dbg`, `--debug`, and why what it
  writes is best effort

### `machine/`: how meaning becomes work

- [Architecture](machine/architecture.md): the frontend, Barb, the machine
  IR and the targets
- [Adding a target](machine/adding-a-target.md): the smallest Faun package that
  runs a program, and what its signatures mean
- [Barb](machine/barb.md): the first-order core's shape
- [Memory](machine/memory.md): reference counting and in-place reuse
- [Ranges](machine/ranges.md): what a number can be, as intervals and
  octagons over the values a program relates

### Decisions and explorations

- [Pattern matching, the domain](forms/pattern-matching-domain.md): the exploration
  behind `is`, arms, leaving lines and loops
- [Host effects](host-effects.md), the
  [effects brainstorm](effects/README.md) and its
  [roadmap](effects/roadmap.md): host APIs to come
- [Lints](lints.md): what is an error, a warning, or left to a linter
- [Diagnostics](diagnostics.md): how the compiler words what it rejects
- [Grammar audit](grammar-audit.md): whether the grammar stays LL(1) and
  free of ambiguity
- [N-body](nbody-performance.md),
  [spectral norm](spectralnorm-performance.md),
  [JSON](json-performance.md),
  [x86-64 code generation](x86-codegen-performance.md) and
  [AArch64 macOS code generation](../crates/targets/aarch64-macos/README.md):
  performance investigations
- [Compile time](compile-time.md): where a compile's work goes, and what
  a standard library checked once would save
- [A checked standard library](std-snapshot.md): the design for checking
  the library when the compiler is built, and the steps there
- [Specializing by ownership](ownership-specialization.md): the design
  for making a definition into versions by how its callers hold its
  arguments and its answer, as by type, and how to measure it first
- [Compression](compression.md): what checksums, DEFLATE and PNG found,
  and the compiler bugs their natural spelling exposes
- [Faun and AI](ai-future.md)
- `archive/`: notes kept for reference that no longer describe the compiler

## Maintenance

- **One owner.** Semantics, rationale, and costs go in the
  note that owns the topic. Another note may say it in a sentence and link
  there.
- **True today.** A concept note describes the language as built on `main`.
  Something planned is marked planned, under an `## Open questions` of the
  note that will own it.
- **A change is written into its note.** A change to the language is argued
  and decided in the note that owns the topic: its reasons and costs in the
  `## Rationale`, the alternatives weighed as `### Why not …?` questions, and
  when it was decided, built or reversed as a dated line in a `## History`
  near the note's end. There are no separate proposals.
- **Rationale returns questions.** Each concept note ends with a
  `## Rationale` of `### Why …?` and `### Why not …?` questions. Each answer
  gives the reason, the cost accepted and, where there is one, the recourse.
- **The source is authoritative for mechanics.** The
  [standard library README](../crates/frontend/std/README.md), the
  [grammar](../crates/frontend/src/grammar.ebnf) and the rejected programs in
  `crates/cli/tests/refused/` say exactly what is accepted. Where a note and
  the compiler disagree, the note is wrong.
