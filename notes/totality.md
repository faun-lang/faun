# Totality

A language is total when every call of a pure function returns a result.
Faun is not: termination is not checked, and a pure call may never return
([computation](computation.md#termination-is-not-checked)). Ori, which Faun
began as a port of, was total, and enforced it. This note owns the
decision: what totality makes simple, what it makes hard, the designs in
between, and what would change the decision.

## What totality is, and is not

Total means every call returns. It does not mean every call returns soon.
A walk counting to 2^64 is total. So totality is a promise about meaning,
not about time or memory.

Safety-critical rules require more. JPL's "Power of Ten" rules for flight
software (Holzmann, 2006) forbid recursion and require every loop to have a
fixed upper bound a tool can check, and MISRA C forbids recursion too. They
need a bound on time and stack, and get it by restricting forms and writing
bounds, which is fuel everywhere. Totality alone would not satisfy them.

There are four ways a language can make the promise:

- **By construction.** Recursion is only through a fixed scheme, such as a
  fold that consumes one constructor each step (Gödel's System T, Dhall).
  Nothing is checked, because nothing else can be written.
- **Structural recursion.** Any recursion is allowed where one argument is
  a part of what was passed in (Agda, Coq by default).
- **Analysis.** The compiler proves descent from the code as written.
  Size-change termination (SCT) composes how each call changes its
  arguments' sizes around every loop, and accepts when every repeating path
  shrinks something. It finds lexicographic and permuted descent on its
  own: `merge`, which shrinks one list in one branch and the other in the
  next, and even Ackermann's function. Ori did this, with no annotations.
- **Measures written by the programmer.** Where no argument shrinks, the
  programmer names a quantity that does, and sometimes proves it. Lean
  writes `termination_by` and `decreasing_by`; Idris and Agda have their
  own forms.

Ori used most of these in turn: recursion only through `fold`, then plain
SCT, then SCT with facts the compiler derived about results, such as
`mod(a, b) < b` where `b > 0`, so `gcd` was proved with nothing written.

## What totality makes simple

### One meaning for pure code

When every pure call returns, and no operation can fail, the order in
which pure code runs cannot be observed: only the result can. A pure
program then means one thing however it is evaluated, eagerly, lazily, in
parallel or reordered.

Without totality a hang is observable, so the language must say what runs.
Faun pays this in `&` and `|` on `Bool`. Code relies on the right side
being skipped where the left decides:

```ruby
even(n) -> n == 0 | odd(n - 1)
odd(n) -> n != 0 & even(n - 1)
```

At zero `0 - 1` is `0`, so evaluating the right side would recurse
forever. So Faun promises it: on `Bool`, `&` and `|` evaluate their right
side only where the left has not decided
([operators](forms/operators.md)).

Totality would not make `&` an ordinary call. A condition's `&` carries the
names an `is` binds to its right, `r is Ok(v) & v < 100`, and `v` exists
only where the left passed, so that right side is evaluated only there in
any language. Totality would remove the need for the promise where nothing
is bound. `select` and `Order.or` are ordinary calls either way.

### Work may move, not only be skipped

Faun keeps one freedom without totality: pure work that nothing needs may
be left out. That is enough for dead code removal, fusion and pruning,
which only skip. It is not enough for optimizations that move work earlier
or speculate:

- evaluating both branches of an `if` and picking one without a jump, as
  C compilers do with `cmov`
- hoisting a call out of a branch, or out of a loop that might not run
- evaluating independent pure calls in parallel
- folding any closed call at compile time

Each runs work on a path that would not have run it, so where that work
never returns, it turns a program that finishes into one that hangs. With
totality all of these are allowed. Without it, each needs a proof that the
work terminates, and constant folding stops at a step budget so that it
cannot hang the compiler.

LLVM deduces `willreturn` for straight-line code and counted loops, and
stops at recursion, which is what SCT decides. Totality covers the case a
conventional optimizer cannot.

### A class of mistakes caught when compiling

Recursing on the list and not its rest, or on `n` and not `n - 1`, was an
error. Without the check, the program hangs when run, and a test that
reaches it hangs instead of failing.

### Functions in the mathematical sense

A total pure function is a function: every input has one result. Reasoning
by equations holds without exceptions, and an `expect` either passes or
fails. Haskell's pure functions have an undefined value at each type, which
is where its equational reasoning gains exceptions.

### Room for types that compute

A type checker that evaluates terms, as dependent types require, would run
user code while checking. In a total language that is safe. In Faun it
could hang the checker ([dependent types](dependent-types.md)). Indexed
types over a separate decidable theory, such as linear arithmetic on
lengths, never run user code, so they do not need totality.

## What totality makes hard

### Programs that terminate for reasons a size analysis cannot see

The check was revived as an experiment in October 2026, on Faun's code as
written, and extended until it proved everything it could. The definitions
left were not shapes the analysis missed. Each depends on the input, on an
invariant of the data, or on what callers pass:

| Definition                          | Why it terminates                 |
| ----------------------------------- | --------------------------------- |
| `bfs`, `toposort`, `groups_from`    | a worklist that fills up, bounded |
| `leaving_order`, `components` walk  | by the set of nodes seen so far   |
| union-find `root`, `back`           | parents point to smaller nodes    |
| `Heap.drain`                        | callers add only finitely many    |
| the float formatter's `widen`       | callers never start it at zero    |
| `mine` (Advent of Code 2015, day 4) | a result exists for that input    |

These fall into three kinds, and only the first looks within reach of an
analysis that needs nothing written:

- **Worklists.** A graph walk, such as Dijkstra's algorithm, terminates
  because each step either visits a node not seen before or removes an item
  from the worklist, and a graph has finitely many nodes. The textbook
  proof is a pair compared in order: the number of nodes not yet seen, then
  the worklist's length. No argument's size shows it, but a set's does. An
  analysis that knew a `seen` set only grows, never past the number of
  nodes, could build the pair itself. Faun already recognizes facts of this
  kind about lists, such as what `put` and `append` do to a length. This is
  unexplored.
- **Invariants of the data.** Union-find's `root` terminates because
  parents point to smaller nodes, which the code keeps true but no analysis
  of the definition can see. It needs a proof, or a type that keeps the
  invariant.
- **Searches.** `mine` terminates because a result exists for its input. No
  analysis can know that, and a bound is the honest form.

Interpreters for a language that can loop, and servers, must not terminate.
Ori's recourse was to put the loop in the runtime, outside the language,
with total handlers.

### Fuel, or a measure written by hand

Where no argument shrinks, the program has to say what does. There are two
ways, and both are text written for the checker:

- **Fuel.** A step count passed down and reduced by one at each step. Faun
  had 71 lines of it in 20 files. The graph library passed every walk
  `stored_edges(graph) + 1`, a helper that existed for nothing else. Worse,
  a limit that is one too small turns a hang into a silently wrong result:
  a drain one short returns a partial walk.
- **A measure.** The quantity that shrinks, written beside the definition:
  the number of nodes not yet visited, or `hi - lo`. Lean's
  `termination_by` is this, often with a proof under `decreasing_by` that
  the measure goes down at each call.

SCT finds descent on the arguments themselves without anything written. A
measure is needed exactly where the quantity is not an argument's size.

### Slower checking, and an analysis that keeps growing

The analysis was 2,315 lines and took 8–41% of `faun check` time on the
example programs: 41% for `libraries/template` and 8% for
`libraries/graph`. Checking a small program in under 10 ms is a goal, and
the pass was the largest single piece of checking that could be removed.

Each extension to prove another shape affected every match the analysis
reads. One experiment to prove a walk over a table of `Bool` marks took
about 540 lines and slowed checking unrelated programs by up to 1.8×. The
October revival ended near 2,900 lines and added 3–10 ms to a check. Ori's
tiers were about 3,100 lines.

The analysis is also trusted. A bug in it accepts a program that never
terminates, and every optimization relying on totality inherits the bug. The
October work found three such bugs in the old checker.

### Verdicts that move

- **Optimization.** Termination was checked again after optimization, and
  at one point a program was accepted or rejected depending on how much had
  been inlined.
- **How a condition is written.** A guard was read in one order of an `&`
  and not the other, or lost when a later clause destructured a parameter.
- **Generic code.** A generic definition is judged at each type it is used
  at. `countdown(n) -> countdown(n - 1) + 1` with a base case at zero is
  proved at `Nat`, whose subtraction stops at zero. It is rejected at
  `Int`, where a negative argument never returns, and at `U8`, where it
  returns by wrapping, but no size shows it. A library author cannot see
  what their definition requires of its type, and a definition that no
  program instantiates is never judged: about 5% of the standard library's
  signatures were never checked.

### Errors that blame the program

The same error is reported for a program that loops and for one that
terminates where the proof is out of reach. The message cannot say which.
Ori kept the two verdicts distinct, and the user still had to change a
program that was correct.

## What Faun does instead

- **Termination is not checked.** A needed call that never returns hangs
  the program, after every effect written before it.
- **Unneeded pure work may be left out.** This keeps dead code removal,
  fusion and pruning sound with no proof. It never lets the optimizer
  conclude that anything terminates, unlike C++'s forward-progress rule.
- **Two connectives choose.** `&` and `|` on `Bool` evaluate their right
  side only where the left does not decide, and a program may rely on it.
  The methods `and` and `or` are ordinary calls
  ([operators](forms/operators.md)).
- **Bounded compile-time work.** Constant folding runs within a budget.
- **Two checks remain.** Exhaustive matching, for its own reasons
  ([pattern matching](forms/pattern-matching.md)), and the rejection of a
  callback wrapped again in each recursive call, which is a limit on what
  can be compiled ([functions](values/functions.md)).

## Rationale

### Why did Faun drop it?

The guarantee caught a real but rare mistake. Every program that recursed
on anything but a part of its input paid for it: fuel, wrong results where
fuel ran short, rejections of correct programs, and a large share of
checking time. The optimizer needed only that unneeded work may be skipped:
fusion and pruning, the two passes that relied on every call returning,
only skip work that nothing needs
([computation](computation.md#why-may-unneeded-work-be-left-out)). Dropping
the check removed the 2,315-line analysis, the fuel, and the graph
library's helpers that existed to compute it. Bounds that mean something,
such as Newton's method's, stayed.

The costs Faun accepted:

- **One meaning for pure code.** Pure code no longer means one thing under
  every evaluation order, and the language has to say where that matters.
  Ori relied on purity and totality to make unused pure work unobservable.
  Faun makes it unobservable by the rule directly.
- **A class of mistake moves to run time.** Recursing on a list instead of
  its rest was rejected, and now the program hangs.
- **No diagnostic for a definition that may not terminate.** The recourse,
  if one is ever needed, is the analysis as an opt-in report and never a
  gate.

A program ported from Ori means the same in Faun, since everything Ori
accepts terminates.

### Why not make recursion total by construction?

Ori first tried a `fold` as the only recursion. It fails on ordinary
programs: a rose tree, whose children are in a `List`, has no field of its
own type to fold over, and mutual families such as an AST's expressions and
statements fold from neither side. JSON is a rose tree and a parser is a
mutual family, so the first two real programs could not be written.

### Why not require written measures, as Lean does?

It accepts everything an analysis accepts and more, and the checker stays
small, since checking a given measure is simpler than finding one. But
every definition whose descent is not on an argument carries a measure,
and often a proof, written for the checker. The worklist programs above
would each gain one. That is the same kind of text as fuel, without the
wrong results, and it works against Faun's aim of short programs.

### Why not total by default, with a `partial` marker?

Idris, Lean and Agda do this. It keeps the checker's cost and its
rejections for every unmarked definition, and adds a word to the language. Totality
is also a property of the whole call graph: one `partial` definition makes
every caller partial, so a guarantee for a program is only as strong as its
least careful dependency.

### Why not track divergence as an effect?

Koka infers a `div` effect for any function it cannot prove terminates,
and F\* separates `Tot` from `Dv`. Nothing is rejected, and the compiler
knows where totality holds. In Faun it would be inferred and not written.
It still needs the analysis, with its cost and its bugs, since an
optimization that trusts the fact must never be given a wrong one: about
2,300 lines kept for a question that the rule for unneeded work makes
unnecessary. It also adds a second kind of purity for a reader to track.

### Why not assume every call returns, as C++ does?

It would give the optimizer everything totality gives it, with no checker.
C++ makes a side-effect-free loop that never ends undefined behaviour, and
LLVM's `mustprogress` lets the optimizer assume such loops end. From the
assumption it derives facts about the code after them, and a false
assumption makes anything possible. With clang, this prints `hello`:

```c
int main() { while (1) ; }
void unreachable() { printf("hello\n"); }
```

The loop has no exit, so the code after it is unreachable, so the loop and
`main`'s return are removed, and execution falls into the next function.
LLVM itself stopped assuming it everywhere: before LLVM 12 it deleted
Rust's `loop {}` (rust-lang/rust#28728), and the fix made forward progress
a function attribute, `mustprogress`, that a frontend opts into.

Faun has no undefined behaviour: no operation fails, and every one returns.
Assuming termination would add the one exception, where a looping bug could
skip a check and run an effect it should not. Faun's rule is the safe half
of the assumption: it permits leaving work out, and never concluding that
anything terminates, so a looping bug is a hang, never a miscompile. The
cost is the optimizations that need that conclusion. Pruning must keep a
compiled loop that never exits even when nothing reads its result, since
the code after it is reached only if the loop ends.

### Why not use what obviously terminates?

Most of what speculation needs is small: straight-line arithmetic with no
recursive call, and a fold over a list, which terminates because the list
is finite. A fact the compiler reads from such code, as LLVM deduces
`willreturn`, would let the optimizer evaluate both branches of a cheap
`if`, or hoist a call out of a branch, with no whole-program analysis, no
rejections and no cost to checking. It would not give pure code one
meaning, so it would not remove the special case in `&` and `|`. This is
unexplored.

### What would change the decision?

- **An analysis that needs nothing written for most real code, and is
  fast.** The October experiment left worklists, invariants of the data
  and searches. If a recognized measure for worklists proved the graph
  library in a few hundred lines and a few milliseconds, requiring totality
  would need a written bound only where one is honest: searches, and
  invariants a type does not keep.
- **Optimizations that only totality allows.** If speculation, parallel
  evaluation or folding without a budget turn out to matter in Faun's
  benchmarks, the semantic case grows.
- **More blessed evaluation.** If more functions than `Bool`'s connectives
  need a promised evaluation order, the cost of not having one meaning for
  pure code is growing.
- **Types that compute.** Full dependent types would need it; Faun has
  ruled them out. Indexed types would not.
- **Running untrusted code.** Totality with a resource limit is a guarantee
  that a program can give to whoever runs it. Faun has no such use today,
  and totality alone does not bound time.

## History

- **2026-09-29:** termination stopped being checked. Porting the graph
  library, whose worklists needed step limits, led to an experiment that
  extended the checker. It worked, at a cost out of proportion to the
  limits it removed.
- **2026-10:** the check was revived as an experiment on Faun's code as
  written. It found three bugs in the old checker, and left the worklists,
  invariants and searches above unproved. The decision stood.

## Related

- [Computation](computation.md): strict evaluation, the rule for unneeded
  work, termination not being checked, and `&` and `|`
- [Dependent types](dependent-types.md): why types that compute are out
- [Pattern matching](forms/pattern-matching.md): exhaustiveness, kept for
  its own reasons
- [Functions](values/functions.md): the error that remains, a callback
  wrapped again in each recursive call
