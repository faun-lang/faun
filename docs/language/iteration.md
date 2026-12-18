# Iteration

This note owns how a Faun program iterates. There are no loops: a walk is
a function calling itself, a fold, or a list's own methods. Faun had loops
for a month. Why they were removed, what that costs, and how both ways
measured are here too. How a name bound again behaves, which every step
relies on, is in
[pattern matching](forms/pattern-matching.md#binding-again).

## How a walk is written

A walk is a clause for each case, and the continuing case calls itself on
the rest. The walks of the
[graph library](../../examples/libraries/graph/src/) are
written this way.

- **A call whose result is its caller's runs in constant stack** on every
  target, so a walk of any length does, through one function or several
  handing it to each other ([computation](computation.md) says which calls
  these are).
- **A list with one owner grows at either end in place.** A worklist reads
  from its front and adds after the rest for a queue, or before it for a
  stack, and neither copies the rest. So breadth first and depth first are
  one walk, passed a function that says where a node's targets go. A
  function passed to a walk is known where it is called, so it costs no
  indirect call.
- **A walk leaves early by returning** instead of calling itself again, by
  `return` from a leaving line or an arm, or by `?`. A fold whose answer is
  settled partway is still a plain `fold`, which the compiler stops reading
  in the shapes it recognizes ([below](#a-fold-that-stops)). One whose
  step may fail is `try_fold`, and a search is `any`, `all` or `find`.
- **A walk inside a walk** returns what it found with the state it was
  passed, and the enclosing walk destructures the pair.
- **A list's methods are walks already.** A recursion that is one of them
  is better written as that method.
- **A walk that pops a stack from its end** is covered as one that reads
  from its front is ([pattern matching](forms/pattern-matching.md#coverage)).

## A fold that stops

A fold says what it answers, not how far it reads. Where the compiler sees
that no later element can change the answer, it reads no further. It sees
this in these shapes, for a fold of a list, or of a range, a `map` or a
`filter` it fuses with:

- **The step matches its state first, and an arm answers it unchanged,**
  as `|state, x| state is (Err(e) then Err(e) ... )`: the state itself, the
  same constructor with the same fields, or the same constant.
- **A chain of `&` or `|` starting with the state,** as `|ok, x| ok & x !=
  at & valid(x)`. Later operands are still read only when the earlier ones
  have not decided the answer.
- **A test that does not read the state answers either the state or one
  constant,** as `|s, x| if x == at then Found else s`: once the state is
  `Found`, it stays `Found`.

These describe the optimizer, not the language: a fold of any other shape
gives the same answer, and may read every element.

## Measured

Two programs were written with loops and again without.

**An assembler and emulator,**
[assemulator-fn](https://github.com/benburk/assemulator-fn): a lexer, an
expression evaluator, a two-pass assembler with macros and includes, and a
runner that steps a CPU. Its 21 loops were rewritten as recursion, folds
and clauses. The result has 626 lines of code against 706, with 2% more
characters. Stepping a CPU through 4.2 million instructions executed
2,879.3 million x86-64 instructions with loops and 2,879.5 million without.

**The graph library,** written three ways: with loops, with the worklist
combinator it had before them (`drain_stack`, passed a visit that returns
the state and what it adds), and as recursion. The recursion executed the
same instructions as the loops, 115.7 billion against 116.0 billion on a
graph of 1.1 million nodes.

| File (lines of code) | Loops   | Combinator | Recursion |
| -------------------- | ------- | ---------- | --------- |
| walk                 | 41      | 45         | 34        |
| toposort             | 20      | 23         | 23        |
| components           | 55      | 53         | 50        |
| dijkstra             | 33      | 33         | 32        |
| **all**              | **149** | **154**    | **139**   |

**Kahn's algorithm,** the case loops were added for, is 15 lines with them,
about 19 without, and 39 in Gleam. Half of Gleam's extra lines are its
library and formatter. The other half is the state, a tuple packed,
unpacked and rebuilt in each branch, which Faun's record patterns and
binding again avoid.

Where each way read better:

- **Recursion, where a walk destructures values.** The lexer's loops walked
  an index. As clauses, each token is the pattern that spells it, as
  `name_length([':', ':', *rest]) -> 2 + name_length(rest)`.
- **Recursion, where steps differ.** Kosaraju's leaving order pops `Enter`
  and `Leave` steps: a clause for each, where the loop tested the step
  twice.
- **Recursion, where a fold accumulates.** Data directives and includes
  became `try_map`, `flat_map` and `flatten` over their arguments.
- **Loops, slightly, where nested walks share state.** Kahn's algorithm, a
  `for` over a node's edges inside a `while` over the ready nodes, became a
  fold inside a recursion with a record of the state between them.
- **Neither, for the combinator.** A visit is a lambda that returns a pair,
  and the reader reconstructs the loop from `drain_stack`'s definition.

One author wrote both versions, the loop versions first, while learning the
language. Some of those loops were clumsy, and part of the gain is the
rewrite.

## Rationale

### Why no loops?

One way to iterate. Recursion, folds and a list's methods existed before
loops and remained after. Loops were a second way to write every walk: a
reader had to know both, and a writer had to choose. Measured, recursion
wrote the same programs as short, ran the same instructions, and read
better wherever a walk destructures values.

Loops also cost the compiler most of name resolution: carrying names into
each iteration and out of the loop, reading a loop's body ahead to find
what it binds again, and separate rules for files carried between
iterations. Removing them removed six keywords and some 1,700 lines of
compiler. It also removed the one reason a branch's assignment had to be
carried past the branch, so a name bound again is a shadow, one rule
([pattern matching](forms/pattern-matching.md#why-does--bind-again-as-a-shadow)).

The cost is in the next answer. The recourse is a plain fold, which the
compiler stops reading once its answer is settled in the shapes it
recognizes, a fold that fails, `try_fold`, and a walk that returns its
state beside what it found.

### Why is there no fold that stops on request?

`List.fold_until`, whose step returned `Continue(state)` or `Stop(state)`,
was a second way to write a fold, and its one advantage was a promise to
stop early. Faun promises no running time, and the compiler already stops
a plain fold whose answer is settled in the common shapes
([above](#a-fold-that-stops)). A walk whose stopping matters more than its
shape returns from a function calling itself, or uses `try_fold`, `any`,
`all` or `find`.

### What does a walk cost that a loop did not?

- **A function and its signature** for each walk, where a loop needed
  none: a three-line loop body becomes a five-line definition.
- **Every value carried is named,** where a loop names only what changes. A
  walk over six values has six parameters.
- **Nested walks that share state** return pairs that the enclosing walk
  destructures, and the outer walk's stack is as deep as the number of
  inner walks.
- **An effect cannot be an arm's value,** so a walk that dispatches on what
  an effect returned needs a function with a clause for each outcome.

An update naming a path, `{asm.macros: macros, *cursor}`, keeps a walk's
state records nested without naming each one on the path
([records](values/records.md#why-may-an-update-name-a-path)).

### Why recursion rather than a worklist combinator?

Before loops, the graph library walked by `drain_stack`, a function passed
a visit that returns the state and the items it adds. It needed no loops
and no recursion in the program, but every walk became a lambda returning a
pair, and the reader reconstructed the loop from the combinator's
definition. It read worst of the three ways measured. With binding again
and record patterns, plain recursion is shorter and states each case where
it happens.

### Why not keep loops for walks inside walks?

That is where they read slightly better, and it is not enough for a second
way to iterate. The two programs measured had five such nests, and each
read about as well returning a pair.

Gleam, the nearest language in spirit, has never had loops, and its users
do not ask for them. An
[Advent of Code report](https://blog.tymscar.com/posts/gleamaoc2025/) after
25 days of loop-heavy puzzles says "Once you stop trying to write loops and
you let it be functional, the solutions start to feel clearer", and names
`fold_until` as its favourite feature. The complaints in Gleam's threads
are about missing typeclasses, derived encoders, `if` and early return.
Faun has `where` bounds, `if`, `return` and `?`. The one complaint about
recursion is from an Erlang veteran: "at some point the neatness of doing
all loops as recursion wears off and it's just tiring."

## History

- **2026-09:** walks were recursion over state records, or the worklist
  combinator, and a name could not be bound twice. Kahn's algorithm took 48
  lines.
- **2026-10-04 to 10-14:** loops were added: `for`, `while`, `continue` and
  `break`. Kahn's algorithm took 15 lines.
- **2026-11-10:** loops were removed, a name bound again became a shadow,
  and `List.fold_until` and `List.try_fold` were added.
- **2026-12-08:** walks handing work to each other in tail position run in
  constant stack, as a walk calling itself did.
- **2026-12-18:** `List.fold_until` was removed. It was a second way to
  fold whose only advantage was a guaranteed early stop, and Faun makes no
  performance guarantees. The compiler was taught to stop a fold of a
  chain of `&` or `|`, or of a test answering the state or one constant,
  so the folds written in its place still stop early.

## Related

- [Pattern matching](forms/pattern-matching.md): clauses, `is`, arms,
  leaving lines, coverage, and binding again as a shadow
- [Computation](computation.md): strict evaluation, and why termination is
  not checked
- [Lints](../compiler/lints.md): a recursion that is a list's method already
