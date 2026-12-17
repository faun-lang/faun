# Faun

Read [the style guide](docs/development/STYLE.md) before changing code
or writing about it. Follow the guide where older code differs.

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

Follow [the benchmarking note](eval/RATCHET.md#choosing-an-optimisation)
when choosing a pass and comparing compiler revisions. The ratchet measures the
compiler here. Comparisons with other languages belong in
[faun-lang/benchmarks](https://github.com/faun-lang/benchmarks), and
performance work compares against its results there. Faun does not depend
on that repository: no flake input pins it, and no test or pull-request
check reads it, so a change to the standard library or the syntax needs no
change there first. The tests keep the few benchmarks game programs they
need in [crates/cli/tests/benchmarks-game](crates/cli/tests/benchmarks-game),
copied under that game's license. The ratchet, the [site](site) and the
[history](history) read a checkout of it, named in `FAUN_BENCHMARKS` or
beside this one at `../benchmarks`, when run by hand or to publish.
