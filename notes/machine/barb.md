# Barb

Barb is Faun's main IR. It stands where GHC's Core does, between the
frontend and machine lowering, and it is smaller: first-order, monomorphic
and in A-normal form, with no lambdas, type abstraction or laziness. Its
[README](../../crates/barb/README.md) is the contract, and the code is in
`crates/barb/src`. This note owns the reasons for its shape that
[architecture](architecture.md#rationale) does not: architecture owns why
the core is first-order ANF, why it is monomorphic, and why a definition is
recognized by shape and never by name.

## What Barb decides

Barb keeps the high-level shape of a program. Types are still constructors,
iteration is still recursion, and a list is still a list. It proves what it
can at that level: list identities and fusion, recognized arithmetic, known
values, lengths and ranges. Storage reuse, reference counts and word widths
belong to machine IR. Instructions and registers belong to the target.

Pure work can be dropped or moved freely. A call that reaches a declaration
is an effect, and keeps its order, its count and its path.

## The schedule

`optimize` runs a fixed list of stages once, with no switches. The stages
shape the program, remove list work, fold what is known, tidy up, and then
split counted walks for the target's word
([ranges](ranges.md#why-copy-a-counted-walk)). The source lists them.

What a program gains from the list work:

- A list built by one walk and read once by another is never built.
  `List.range(n).fold(...)` is one loop that counts up, and so is
  `xs.zip(ys).map(f).sum()`.
- A list that a counting walk builds, read only by position and by length,
  is never built. `xs.get(i)` of `List.range(n).map(f)` is `f` evaluated at
  `i`.
- A list literal that is only compared is never built. `key == [grey]`
  compares the key's element.
- A definition that takes nothing and does work is evaluated once
  ([computation](../computation.md#a-constant-is-worked-out-once)).

## Rationale

### Why does a recognized definition keep its body?

The body is the meaning. The recognized fact lets a pass fold the call, and
lets a target use one instruction for it. A target without the instruction
runs the body, so the 6502 runs the standard's float routines as written.
The cost is that a recognition that misses costs speed. It never changes
what a program means.

### Why does recognition never read the target?

What is recognized of a definition depends on its code alone. So the
frontend passes Barb only the program: its types, its functions, its entry,
and which declarations the target provides. The machine tier tells Barb
four things about a target when it optimizes for one: what each routine
returns, what the entry is passed, how long a list can be, and how wide a
word is.

### Why exactly one entry?

Every optimization is rooted at the entry. What the entry does not reach is
dropped, and only the entry's parameters and the results of routines come
from outside. A library has no entry, so it stops at the frontend's checks
and never becomes Barb. The cost is that a second place to enter a program,
such as a thread or an interrupt step, needs a change to this rule
([concurrency](../concurrency.md#what-the-compiler-has-to-know)).

### Why is a bit count recognized on every target?

A definition that takes a word is read as arithmetic modulo its width, and
its terms are matched against Hacker's Delight's branch-free count of ones
and the two counts of zeros built on it. A machine with the instruction
writes it. A machine without it writes the same shifts and masks where the
count is needed. So no target needs a rule of its own. The cost is that a
count spelled another way, such as a recursion that clears one bit each
step, runs its body.

### Why is an enumeration's place recognized only for eight cases or more?

An enumeration is stored as the place of its case. So a definition that
returns each case's place returns what it was passed, and the definition
that goes back does so after one comparison. Each is recognized by running
its body on every case. A match on fewer than eight cases is better
inlined where it is called.

### Why does Barb not choose representations?

A representation depends on the target's word, and a program cannot
observe which one it got. So Barb classifies each type's shape and derives
ranges, lengths and purity, and machine IR chooses: a natural known to fit
8 bits is a byte, a sequence is a buffer, a product is flattened into its
fields.

### Why are facts derived and not passed between passes?

A pass rewrites the program, and a fact computed before the rewrite may no
longer hold. So a pass derives the facts it needs from the program as it
stands. Only recognition is cached, because rewriting a body keeps what the
body means. The cost is that some facts are computed more than once.

### Why is a value from outside only what the target says of it?

The range of a value the program builds is evaluated from the code that
builds it. A value from outside, such as the result of a routine or a
parameter of the entry, has only the range the target states. No field is
assumed to contain the same thing everywhere. So bytes read from a file are
bytes because the routine that reads them says so.

### Why not read ranges inside the schedule?

It was tried: ranges were read before simplification, to replace a
comparison that they decide by its result. It doubled compile time on the
programs with the most to analyse, and no program ran measurably faster. A
remainder that the ranges call redundant is also often what kept its number
small, and analysis can no longer see that once the remainder is replaced
by its dividend. So ranges are read once, after the schedule.

### Why is a range built front to back?

Fusion reads only a walk that produces elements in the order a reader takes
them. `List.range(n)` was built from the end, so a fold could not read it
as it was built. Built front to back, `range` is a producer as `map` is.
Queens, whose range is filtered and mapped through recursion, then ran 27%
fewer instructions on x86-64.

`List.repeat` still builds from the end. Front to back, evaluating a known
repeat at compile time appended to a list one walk at a time, which cost a
third more compile time for inflate's table of zeros. A walk that pushes
the same value every step builds the same list from either end, so fusion
reads it as it is.

### Why evaluate an element where it is read?

A list read by position, `xs.get(i)` with `i` counted up to `xs.len()`,
stored every element at once to read each one once. On x86-64 that took
nine times the memory of the same sum written as a fold.

An element must never be evaluated more often than building the list
evaluated it. So the reader must read one position per step, at a position
that it counts up by a known number, and the list must be read by that one
call alone. A table built once and looked up many times, such as `crc32`'s,
is still built. So is a list read from its end, or passed to anything else.

### Why copy a definition for a construction and not inline it?

`key == [grey]` calls `equals`, which calls itself, and inlining stops at a
recursion. Most definitions that destructure a list are recursions. A copy
that takes the construction's fields is what inlining one step would leave,
and the rest of the recursion is still the original's.

The cost is size. A copy is kept only where it decides a match, and only
for a body that may run more than once. It is also kept only where a copy
for each constructor copies no more than inlining one callee would. md5's
four-word digest flattened through `flat_map` would need four copies of a
walk for a list built once, and gets none.

## History

- **2026-11-17:** `List.range` builds front to back. Before, it built from
  the end and no fold could fuse with it.

## Related

- [Architecture](architecture.md): the tiers, and why the core is
  first-order ANF recognized by shape
- [Ranges](ranges.md): what a number can be
- [Memory](memory.md): what machine IR does with Barb's facts
- [Computation](../computation.md): what pure work the compiler may drop
