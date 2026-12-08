# Notes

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

- [Computation](computation.md)
- [Iteration](iteration.md): why there are no loops
- [Totality](totality.md): why Faun dropped it
- [Types](types.md)
- [Dependent and indexed types](dependent-types.md): why Faun leaves them
  out
- [Concurrency](concurrency.md): left open
- [Anti-features](anti-features.md): everything left out, each linked to
  its owner

### `values/`: what exists

[Numbers](values/numbers.md), [floats](values/floats.md),
[strings](values/strings.md), [tags](values/tags.md),
[records](values/records.md), [tuples](values/tuples.md),
[collections](values/collections.md) and
[functions](values/functions.md).

### `forms/`: how programs are written

[Syntax](forms/syntax.md), [pattern matching](forms/pattern-matching.md),
[methods](forms/methods.md), [operators](forms/operators.md),
[modules](forms/modules.md), [naming](forms/naming.md),
[effects](forms/effects.md) and [debugging](forms/debugging.md).

### `machine/`: how meaning becomes work

[Architecture](machine/architecture.md), [Barb](machine/barb.md),
[memory](machine/memory.md), [system memory](machine/system-memory.md),
[ranges](machine/ranges.md) and
[adding a target](machine/adding-a-target.md).

### Decisions and explorations

- [Host effects](host-effects.md): how a target supplies the host
- [Host API design](effects/README.md): why each host contract has its
  shape, what is ruled out, and what is open
- [Lints](lints.md) and [diagnostics](diagnostics.md)
- [Specializing by ownership](ownership-specialization.md): a design, not
  built
- [Compression](compression.md): what writing DEFLATE and PNG taught
- [Ratchet findings](../ratchet/FINDINGS.md): what the measurements
  taught, and the experiments not to repeat
- [Faun and AI](ai-future.md)
- [Tutorial plan](tutorial-plan.md): the chapters to write, in what
  format, and why

## Maintenance

The language changes daily. A note is written so that most changes do not
touch it.

- **Reasons, not mechanics.** A note states what is true of its topic in a
  few sentences, then why. The
  [grammar](../crates/syntax/src/grammar.ebnf), the rejected programs in
  `crates/cli/tests/refused/`, and the
  [standard library](../crates/frontend/std)'s source with its `expect`s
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
