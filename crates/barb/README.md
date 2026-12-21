# barb

Barb is Faun's main IR: a small backend language with value semantics,
where the compiler selects every representation.

It sits where GHC's Core does, between the frontend and machine lowering,
but it is smaller: first-order, monomorphic and in A-normal form, with no
lambdas, type abstraction or laziness. There are five expression kinds.
Barb keeps the high-level shape of a program: types are still
constructors, loops are still recursion, a list is still a list. Because
the program says so little, there are few concepts to learn, and the
patterns worth optimizing are easy to find.

## Goals

- Competitive with LLVM with a fraction of the code
- Better code generation on tricky targets, such as the 6502
- Easy to add new backends

## Where Barb sits

The frontend supplies fully monomorphized, defunctionalized definitions.
Barb validates their structure, recognizes what they compute, derives facts
about them, and rewrites them while preserving value and effect semantics.
Its output is still Barb, which machine lowering consumes along with the
facts.

A proof or a rewrite goes in the earliest tier that can express it
correctly. Barb owns list identities and fusion, recognized arithmetic,
known values, sequence lengths and value ranges. Profitability that
depends on the target, and where a value is stored, stay below Barb.

## The IR

```
body ::= (x = expr)* expr         bindings, then the term that answers

expr ::= x                        a local, read back
       | Ctor(x*)                 a saturated construction
       | value                    known outright, held encoded
       | name(x*)                 a saturated call to a top-level name
       | match x { arm* }         an arm per constructor, in tag order

arm  ::= Ctor(x*) -> body         fields bound as the next locals

x    ::= a parameter, a binding, or a field an arm bound
```

## Semantics

What a Barb program means, and so what every pass keeps. A frontend may
rely on these; a pass that breaks one is wrong.

- **Values only.** A value is what it holds, never where: there is no
  identity, so a value may be copied, shared or rebuilt freely.
- **Representation is compiler-selected.** A frontend says what each type
  holds structurally. Barb classifies its shape and derives facts about its
  values. Machine lowering chooses its representation using those facts and
  the target's capabilities, and a program cannot observe which it chose.
- **Bodyless calls are observable** where the name ends in `!`. Their order among themselves, how often
  each is made and on which paths are kept as written. A function whose
  calls reach one is observable too. There is no world value threaded
  through them: this rule is what orders them.
- **Pure work is only work.** A function reaching no observable call is pure.
  So is a bodyless one whose name has no `!`, such as one that ends the
  program because it has no answer.
  Its calls, and constructions, matches and recognized operations, may be
  left out where nothing reads them, moved to either side of an observable
  call, and moved onto only the paths that read them, even where they would
  not have come back: a hang that moves past an effect lets that effect
  happen first.
- **Optimization does less work, never more.** Each pass aims to do no more
  work on any path than its input did; inlining copies code, not
  evaluations. So an operand a function reads on only some paths tends to
  be worked out only on those once the function is inlined, which is how a
  frontend's lazily-read operators come out lazy without a rule of their
  own. That is the optimizer's doing, under its budgets, and not a promise:
  a frontend wanting it guaranteed emits the match itself.
- **What never comes back answers any type.** A call of a definition whose
  result type is uninhabited never answers, so it may answer an arm of any
  type: an arm the frontend knows no value takes. Machine lowering reads
  such a definition as one that never returns, and the joins after the arm
  take their width from the other arms alone.

## Input program requirements

Barb has value semantics. A bodyless call is a value the target computes.

- **Fully defunctionalized and monomorphized.**
- **Well-typed and exhaustive.** Validation checks structure, not types.
- **Functions with bodies need not stop.** A call whose answer is needed
  and never comes back hangs the program there. Pure work whose answer is
  not needed may be left out, so whether it would have stopped is not
  observable. Nothing is concluded from a call having answered.
- **Bodyless functions are implemented by the target**, and represent
  effects among other things. One whose name ends in `!` is observable,
  and any other is pure, as under Semantics.
- **No identity or layout.** Because representation is selected for you,
  there is no pointer equality, reference identity or identity hashing; no
  sizeof, alignment, layout-dependent serialization or casts between
  representations; and no weak references or finalizers.
- **The whole program is available.** Dynamic linking of libraries may come
  later.
- **Exactly one entry.** Every program has one function a target enters,
  and validation refuses a program without it. Everything is rooted there:
  sweep keeps what the entry reaches, range analysis takes only the entry's
  parameters as coming from outside, and specialization never binds them.
  A library has no entry, so it never reaches Barb; the frontend's checks
  are all a library needs. Every defined function is still validated, so
  what is checked is everything written and what is kept is what runs.
- **Nothing to declare about floats or text.** A frontend that wants
  hardware floats uses the standard's float routines, which Barb knows by
  their code. Text and byte lists need no marking: a backend holds any
  sequence of byte-wide elements as bytes.

## Nothing is blessed, only recognized

Barb has no built-in integers, lists or strings. A number is recursion over
constructors, and `Bool` is a two-constructor type like any other. Barb
works out what a definition computes from its code, never from its name,
and records it as a fact.

A recognized definition keeps its body. The body is the meaning; the fact
lets passes fold a call and lets a target use one instruction for it. A
target without the instruction walks the body. A definition written some
other way is not recognized and runs as written: a miss costs speed, never
meaning.

Barb recognizes arithmetic on naturals from induction equations, sequence
operations from the clauses that walk a sequence, left rotations, counts
of a word's bits, and recursive tree builders and readers. It classifies
every type by its constructors, and a type shaped as a sequence also by
whether the program extends values of it that are still in use: names and
constructor order play no part, and nothing marks a byte list or text. `Facts` and `TypeShape` in
`src` list what is recognized.

No equation shows that a routine walking bits rounds as IEEE 754 does, so
Barb knows the standard's own float routines by fingerprint: a hash of a
definition's code and everything it calls, after canonicalizing, with no
name or ID in it. `just bless` writes the table from the standard. The
standard's float expectations run both with the instructions and by
evaluating every body, which keeps the table honest.

Recognition depends on a definition's code and nothing else, so every
target is told of the same operations. Whether one becomes an instruction
or a call of its body is the machine tier's choice.

`optimize` is the one way in. It returns the program and its facts
together, since rewriting a program renumbers what its facts are indexed
by. [The Barb note](../../docs/compiler/barb.md) has the reasons for this
shape.

## Why this over LLVM

- LLVM makes a frontend choose a representation before it knows the
  target. Barb picks one per target, from facts about the values.
- Barb has no pointers, so it never needs alias analysis. Purity is a walk
  of the call graph, not a proof about memory.
- Barb has no undefined behavior. Every operation answers, hangs, or is an
  effect the target defines.
