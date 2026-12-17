# Faun documentation

These notes explain what Faun programs mean, why the language is shaped the
way it is, and how the compiler turns meaning into machine work. Each topic
has one owning note, which states what is true today and returns the
questions a newcomer would ask: why this, and why not the alternatives.

The organizing idea is in the [README](../README.md): see how far a small
set of mechanisms goes toward C-like speed, Python-like concision and
Rust-like safety. Most rationale here is an argument that some mechanism is
not needed.

## Reading map

### The model

- [Computation](language/computation.md)
- [Iteration](language/iteration.md): why there are no loops
- [Totality](language/totality.md): why Faun dropped it
- [Types](language/types.md)
- [Dependent and indexed types](language/dependent-types.md): why Faun leaves them
  out
- [Anti-features](language/anti-features.md): everything left out, each linked to
  its owner

### `language/values/`: what exists

[Numbers](language/values/numbers.md), [floats](language/values/floats.md),
[strings](language/values/strings.md), [tags](language/values/tags.md),
[records](language/values/records.md), [tuples](language/values/tuples.md),
[collections](language/values/collections.md) and
[functions](language/values/functions.md).

### `language/forms/`: how programs are written

[Syntax](language/forms/syntax.md), [pattern matching](language/forms/pattern-matching.md),
[methods](language/forms/methods.md), [operators](language/forms/operators.md),
[modules](language/forms/modules.md), [visibility](language/forms/visibility.md),
[effects](language/forms/effects.md) and [debugging](language/forms/debugging.md).

### `compiler/`: how meaning becomes work

[Architecture](compiler/architecture.md), [Barb](compiler/barb.md),
[memory](compiler/memory.md), [system memory](compiler/system-memory.md),
[ranges](compiler/ranges.md) and
[adding a target](compiler/adding-a-target.md).

### `development/`: how code here is written

[Style](development/STYLE.md): the rules for the compiler's Rust, for Faun
code and its libraries, and for commits.

### Decisions and explorations

- [Host effects](language/host-effects.md): how a target supplies the host
- [Host API design](language/effects/README.md): why each host contract has its
  shape, what is ruled out, and what is open
- [Lints](compiler/lints.md) and [diagnostics](compiler/diagnostics.md)
- [Compression](compiler/compression.md): what writing DEFLATE and PNG taught
- [Ratchet findings](../eval/ratchet/FINDINGS.md): what the measurements
  taught, and the experiments not to repeat

### Design explorations

- [Concurrency](design/concurrency.md)
- [Documentation websites](design/documentation.md): `faun docs`, what a
  page shows, and how a library publishes one
- [Specializing by ownership](design/ownership-specialization.md)
- [Lookups that cannot miss](design/lookups-that-cannot-miss.md): bindings
  proved not to fail, explored and not pursued
- [Faun and AI](design/ai-future.md)
- [Tutorial plan](design/tutorial-plan.md): the chapters to write, in what
  format, and why

## Maintenance

The language changes daily. A note is written so that most changes do not
touch it.

- **Reasons, not mechanics.** A note states what is true of its topic in a
  few sentences, then why. The
  [grammar](../crates/syntax/src/grammar.ebnf), the rejected programs in
  `crates/cli/tests/refused/`, and the
  [standard library](../std)'s source with its `expect`s
  say exactly what is accepted, and they are checked. Where a note and the
  compiler disagree, the note is wrong.
- **Few examples.** Show syntax inline, and only where a reason cannot be
  read without it. A fenced `` ```ruby `` block is run by the `docs` test,
  and every one is a place to update. A block that is not a whole program
  is marked `` ```ruby ignore ``.
- **Nothing that names code.** No file, function or pass names, no lists
  that mirror the compiler, and no measurement except the one a decision
  rests on.
- **One owner.** Semantics, rationale and costs go in the note that owns
  the topic. Another note says it in a sentence and links there.
- **True today.** A note describes the language as built on `main`.
  Something planned goes under the `## Open questions` of the note that
  will own it, as the decision and its reason, not a design.
- **A change is written into its note.** A change to the language is argued
  in the note that owns the topic: its reasons and costs in the
  `## Rationale`, and the alternatives weighed as `### Why not …?`
  questions. A `## History` has a dated line only where a decision was
  reversed. There are no separate proposals.
- **Rationale returns questions.** Each note ends with a `## Rationale` of
  `### Why …?` and `### Why not …?` questions. Each answer gives the
  reason, the cost accepted and, where there is one, the recourse.
