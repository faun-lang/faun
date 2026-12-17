# Lookups that cannot miss

Programs often read a list at an index they know is valid, and still write
`tasks.get(id).ok_or(no_task)` with a placeholder that is never returned. This
note owns the idea of a binding that is accepted because the compiler proves
its other cases impossible, `Ok(item) = list.get(2)`, and the question
underneath it: what the language would promise to prove.

**Explored, and not pursued.** Only the rule that needs no proof is built:
a binding whose other cases cannot be built by type
([rule 0](#0-other-cases-impossible-by-type)). Bindings proved from values
are not pursued, for three reasons:

- **A placeholder costs nothing where it matters.** Where Barb shows an
  index in range, the `Err` branch of `ok_or` is dead and its placeholder is
  never built. What remains is one call written in the source.
- **The cheap rules do not reach the real sites.** Literal indices, indices
  from iterating the same list and a dominating length check cover none of
  the 32 placeholders in the ports below.
- **The rest costs what Faun has declined.** Reaching handles and tables
  needs indexed or refinement types
  ([dependent types](../language/dependent-types.md)), or acceptance that
  depends on the optimizer's bounds. Both are rejected.

## The idea

A binding's pattern must match every value it is passed
([pattern matching](../language/forms/pattern-matching.md#patterns)), so
`Ok(item) = list.get(2)` is rejected today, with help to write `list.get(2)
is Ok(item) else return …`. The idea is to accept it where the `Err` cannot
happen, and to reject it with the same help where the compiler cannot show
that.

Whether a program compiles must not depend on how clever the optimizer is.
Barb already finds most of these indices in range
([ranges](../compiler/ranges.md)), but its bounds grow and shrink with every
change to the solver, its domain and its widening. A program accepted
because of them would stop compiling when a release changed a threshold. So
the question is which fixed, documented rules the frontend would check,
independent of Barb.

## What the programs need

The Are We Fast Yet, plb2, Koka and Lean ports in the examples repository
read lists and maps by key at 47 places besides `host.args()`. Sorted by why the
index is valid:

| Why the index is valid                                        | Sites |
| ------------------------------------------------------------- | ----- |
| A handle into a table in a record, made when an entry was put | 14    |
| A position below a table's size, fixed where it was built     | 13    |
| A parameter, bounded by a check or a length in a caller       | 5     |
| Nothing: the miss is real, as at the end of input             | 15    |

The handles are Richards' tasks and packets, DeltaBlue's variables and
constraints, Havlak's blocks, loops and nodes, and union-find's entries. The
fixed tables are plb2-sudoku's 729 rows and 324 columns and matmul's rows.
The parameters are Permute's swap, Sieve's flags and Richards' data. Every
one of the 32 with a placeholder is valid for a reason that crosses a
function or a record field. None reads a list it built in the same body
with a literal index or an index from its own `indices`.

## Rules, from least to most

Each rule set is weighed by what the compiler would start guaranteeing,
what survives refactoring, what its error says, and whether it reaches
beyond `get`.

### 0. Other cases impossible by type

A binding is accepted where coverage shows its pattern matches every value
of the type. A closed tag row with no tags, `[]`, has no values, so a
constructor with a field of that type can never be built. `Result(a, [])`
has only `Ok` values, and `Ok(v) = r` covers it. This is the one rule
built:

```ruby ignore
pair : Nat -> Result((Nat, Nat), [])

Ok((low, high)) = pair(n)        # accepted
Ok(item) = [4, 5, 6].get(2)      # rejected: the missing case is `Err(_)`
```

- **Guarantee:** nothing new. Coverage already decides every binding, and
  the empty row is a type it already names.
- **Refactoring:** the fact is in a signature, so a binding keeps compiling
  wherever the value comes from.
- **Error:** today's, naming the missing `Err(_)`.
- **Reach:** any type. `Int.from_nat` returns `Result(Int, [])` already, so
  a numeral's conversion can be destructured.
- **Gap:** an error row left unconstrained is not `[]`. A `try_fold` whose
  step never fails has an error type that nothing fixes, and coverage sees a
  variable. Closing such a row to `[]` is an inference change, left open.

It does nothing for `get`, whose type always includes `Err(OutOfBounds)`.

### 1. A literal index into a list of known length

`[a, b, c].get(1)`, or a list whose length its type states. This is Zig's
rule: an index known when compiling into an array of known length is
checked then.

- **Guarantee:** a length for every list literal, and that `get` means what
  `list.fn` says. The compiler recognizes nothing about a list by its name
  ([collections](../language/values/collections.md)), so the rule needs
  either that recognition or a way for a library to state the fact.
- **Refactoring:** a list passed to a helper has no literal length, so
  extracting a function breaks compilation.
- **Reach:** no site in the ports. A list of known length read at a known
  position is a tuple, and a tuple is destructured by a pattern already
  ([tuples](../language/values/tuples.md)).

So rule 1 is the question of whether Faun needs fixed-length data, not a
rule about bindings.

### 2. An index from iterating the same list

`xs.indices()`, `xs.enumerate()` or `List.range(xs.len())`, then
`xs.get(i)`.

- **Guarantee:** the index carries which list it came from. Values never
  change, so `xs` names one value until it is bound again, and the frontend
  tells a shadow from the original. But `xs = xs.set(i, v)` keeps the
  length, and the rule would forget it unless it knows `set`, `update`,
  `replace`, `swap` and `map` keep lengths. That is a table of library facts
  in the checker, or a contract language for libraries to state them.
- **Refactoring:** an index passed to a helper with the list loses its
  origin unless the signature says it, which is an indexed type (rule 4).
- **Reach:** where the walk has both, `enumerate` and `zip` already give the
  element with no lookup. plb2-sudoku's `List.range(729)` over a table built
  by `List.range(729).map(…)` needs the length to pass through `map`.

### 3. After a dominating check

`i < xs.len() else return …`, a guard, or an `is` on the length, then
`xs.get(i)`.

- **Guarantee:** flow-sensitive facts in the checker, as Kotlin's smart
  casts and TypeScript's narrowing are. Each documents a set of shapes it
  follows, and each set has grown release by release. The facts end at any
  rebinding of `i` or `xs`, and `len` and `get` must again be known.
- **Refactoring:** moving the check into a helper drops the fact, which is
  the best known complaint about smart casts. Kotlin added contracts so a
  function could carry it out.
- **Reach:** Map lookups after `contains`, `first` after `is_empty`, `Nat`
  subtraction after `>=`.
- **Saving:** none. The check is one line, and `xs.get(i) is Ok(x) else
  return …` is the same line with the element bound. Faun's `is … else`
  already is the dominating check, fused with the read. Richards' one check
  compares with a constant, not the list's length, so it would not count.

### 4. Indexed or refinement types

An index whose type says it is below a list's length, checked by
unification of sizes or by a solver. Liquid Haskell, Dafny, Idris'
`Fin n` and Lean's `xs[i]'h` are this.

- **Guarantee:** a sublanguage of sizes or predicates, with its own errors
  ([dependent types](../language/dependent-types.md)).
- **Refactoring:** survives, since the fact is in the signature. That is
  also the cost: every helper between the table and the read states it.
- **Reach:** the only rule that reaches handles and tables kept in records.
  A handle stays valid only while its table never shrinks, so even a solver
  needs the table's history, or a handle branded with its table, as Rust's
  `indexing` crate brands one with a lifetime.

Lean shows the trade. `xs[i]` asks a tactic to prove `i < xs.size`, and
what that tactic proves changes between releases, which is the dependence
on cleverness this note set out to avoid. Dafny's proofs are known to break
when Z3 is upgraded. Lean's way out, `xs[i]!`, panics and returns the
type's default, so it needs a default as Faun's `ok_or` does.

## The alternatives

### a. An index that aborts, `xs[i]`

Rust's and Swift's indexing stops the program on a miss. Faun has no panic
([anti-features](../language/anti-features.md)): pure code that could stop
would be an effect fixed in place, as a trapping division would be
([numbers](../language/values/numbers.md#why-does-division-by-zero-return-zero-and-a--0-return-a)).
Adding one for indexing reopens that decision for every operation, and the
ports also asked for it for "can't happen" throws. If it comes, it comes as
its own decision, with indexing as one use.

### b. Total APIs that need no index

`enumerate`, `zip`, `map2`, `fold` with the element, and `replace` with `set`
already replace an index where the walk holds the list. They do nothing for
a handle stored in a record, which is the largest group.

### c. Fixed-length data

A tuple is a fixed-length list whose reads cannot miss. Size indices, the
tier [dependent types](../language/dependent-types.md#indexed-types) names
as the experiment worth running, would extend that to a `List` whose length
is a type: plb2-sudoku's tables and a matrix's rows. They need no solver.
They do not reach handles.

### d. The binding

Rule 0 is built and costs nothing. Rules 1 to 3 cover none of the 32
placeholder sites in the ports, and each needs the checker to know library
facts by name or a contract language to state them. Rule 4 is indexed
types.

## Recommendation

Keep the binding's rule as it is: `P = e` compiles exactly where coverage
of `e`'s type says `P` matches every value. Coverage treats `[]` as having
no values. Do not add proofs about values to the
frontend. Whether `Err` is reachable at run time stays Barb's question,
answered for speed alone: where Barb shows an index in range, the
placeholder of `ok_or` is never built and costs nothing.

The handles and tables in the ports are evidence for size indices, to be
weighed under [dependent types](../language/dependent-types.md), and for a
decision about aborting, under
[anti-features](../language/anti-features.md). Neither is decided here.

## Open questions

- Whether an error row that inference leaves unconstrained should close to
  `[]`, so that `Ok(total) = xs.try_fold(…)` with a step that cannot fail is
  accepted.
- Whether an arm for a constructor that cannot be built, `Err(_)` of
  `Result(a, [])`, should be rejected as a clause that cannot run. It is
  accepted today, since rejecting it would break code written before the
  empty row was understood.
- Whether a table of handles is common enough to deserve a library type, a
  growing arena whose handles are only made by adding an entry. Without a
  brand on the handle, a handle from another arena of the same type still
  needs a placeholder or a meaningless value, as an `x_unchecked` function
  returns ([style](../development/STYLE.md#questions-fallbacks-and-failures)).

## Rationale

### Why must acceptance not depend on Barb's bounds?

A program that compiles today should compile after the next release.
Barb's bounds are a search whose result changes with its domain, its
thresholds and the order it walks definitions in
([ranges](../compiler/ranges.md)). Tying acceptance to them would turn an
optimizer change into a breaking change, and make the error for a rejected
binding "the solver could not show `i < len`", which names nothing in the
program. The cost is that a program the optimizer can prove safe still
writes its placeholder.

### Why is the type-only rule safe to promise?

It adds no reasoning about values. A constructor is impossible because one
of its fields has a type with no values, which the type says and which no
program can change. Rust stabilized the same rule in 1.82: `let Ok(x) = r`
where the error is `Infallible`. The cost is small: a reader must know that
`[]` is empty to see why the binding is accepted.

### Why not the dominating check, when Kotlin and TypeScript have it?

Their checks guard a read that has no result of its own to test: a nullable
variable, a union. In Faun the read returns a `Result`, and `is … else`
tests and binds it in one line, so the check would be a second line saying
the same thing. The cost is that a check written for another reason, such
as Richards' comparison with a constant, still needs the `is … else`.

### Why not a rule that grows a little each release?

A rule that only grows never breaks a program, but every program then
compiles only on releases since its rule was added, and the rule's
documentation is the compiler's source. Kotlin's smart casts and
TypeScript's narrowing both work this way, and both are explained by long
lists of shapes that do and do not narrow. Faun prefers one rule a reader
can hold: a binding compiles where its type is covered.

### Why not prove handles valid?

A handle is valid because of the history of the table it indexes: entries
were added and never removed. No local rule sees history, and a solver sees
it only through a type that mentions the table. That is the full cost of
[dependent types](../language/dependent-types.md#why-not-refinement-types)
for one idiom, whose recourse today is one `ok_or`.

## Related

- [Pattern matching](../language/forms/pattern-matching.md#coverage): what
  a binding must cover, and the empty row
- [Dependent types](../language/dependent-types.md): indexed types, and why
  refinements were declined
- [Collections](../language/values/collections.md): `get` and the tags a
  lookup returns
- [Ranges](../compiler/ranges.md): the bounds Barb finds, for speed
- [Anti-features](../language/anti-features.md): no panics
