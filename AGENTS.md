# Faun

Read [the style guide](docs/development/STYLE.md) before writing Faun code,
such as the standard library, or writing about it. Follow the guide where older code differs.

## Commits and pull requests

- The subject is an instruction in about 70 characters: "Split register
  allocation into liveness and assignment". Reasons go in the body.
- One kind of change to a commit. A rename, a restructuring and a
  behaviour change are three commits.
- A refactor must not change what the compiler produces. `just compare`
  should report every image identical.
- Leave a file you touch better than you found it: rename
  what uses old vocabulary, replace tuple parameters with named types,
  delete comments that restate the code, and make private what nothing
  outside uses. Keep these as their own commits, apart from the change you
  came to make.

## Compiler changes

List the facts needed to prove a change safe and those needed to decide
whether it pays. Make each decision at the earliest tier with those facts.

- **Frontend** owns source diagnostics, types and desugaring.
- **Barb** owns value semantics, effects, recursion, logical readers and fusion.
- **Machine IR** owns layouts, buffer aliases, capacity, claims and storage reuse.
- **Targets** supply machine limits and own calling conventions and instructions.

Check existing analyses and passes first. If a later pass exposes another
case, reuse the rule. Carry proofs across tiers while they remain valid.
Keep target limits explicit.

Test the rewrite and a case it must decline. Inspect the next tier with
`faun emit` and measure effects on relevant workloads and targets.
Update [the architecture guide](docs/compiler/architecture.md#where-a-pass-belongs)
when responsibilities change.

## Tooling

Consolidate and simplify. Prefer fewer commands, scripts and recipes.
When tooling duplicates something, delete one rather than keep both.
Deleting something that turns out to be needed is cheap to undo;
accumulating bespoke tooling is not.

Follow [the note on comparing compilers](eval/README.md#choosing-an-optimization)
when choosing an optimization. `just compare` measures this compiler against
another revision of itself. Comparisons with other languages belong in
[faun-lang/benchmarks](https://github.com/faun-lang/benchmarks), which this
repository's tests and checks never read. Only the [site](site) does, for its
examples and history, from a checkout named in `FAUN_BENCHMARKS` or at
`../benchmarks`.
