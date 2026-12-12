# Dependent types

This note owns why Faun has no dependent types and no user-written proofs,
and the one restricted form that is left open,
[indexed types](#indexed-types).

A dependent type is a type that mentions a value: a list whose type says
its length, or a function whose result type depends on its argument. In a
full dependent language any program term can stand in a type, and the
checker decides whether two types are equal by evaluating those terms.

## What Faun has instead

Faun's types are Hindley–Milner with rows ([types](types.md)). A type never
mentions a value, and type checking never runs a program. Other means cover
what dependent types cover in other languages, and none needs a signature:

- **Exhaustive matching.** Every match covers every value of its type, so
  there is no partial function to prove safe
  ([pattern matching](forms/pattern-matching.md)).
- **Operations defined for every input.** Where a dependent language would
  require a proof that an index is in range or a divisor is not zero, Faun
  returns a value for every input: a lookup out of range is an `Err`, and
  division by zero is zero ([collections](values/collections.md),
  [numbers](values/numbers.md)).
- **Invariants kept by a module.** A type with a private constructor can be
  built only by its own module, which checks the value once. The invariant
  is kept by who may build the value, not by a proof carried with it.
- **Linear resources.** A resource must be consumed exactly once on every
  path, checked with nothing written ([effects](forms/effects.md)).
- **Failure rows in signatures.** A signature's row says exactly which
  failures a function can return, and the checker checks the body against it
  ([tags](values/tags.md)).
- **Facts found by shape.** The compiler derives what it needs from what a
  definition computes, not from a declared type. Range analysis finds which
  values fit a machine word ([ranges](../compiler/ranges.md)).
- **Tags as type parameters.** A type parameter that no value uses can
  carry a state, so a function can require a door that was opened. This is
  the lowest tier of indexed types, and it needs nothing new.

## Indexed types

Indexed types are an open question, not a decision. An indexed type
mentions a value drawn from a small language of its own, typically natural
numbers under linear arithmetic. Two restrictions make it cheaper than a
full dependent type:

- **The index language is fixed, small and decidable,** and separate from
  the program's terms. A sum of indices is in it. A product of two
  variables is out, since it makes the theory undecidable. No index ever
  calls a definition the program wrote.
- **Type equality is decided by a solver, not by evaluation.** No one
  writes a proof, and the checker never runs the program.

| Kind           | A type may mention   | Checked by           | Example   |
| -------------- | -------------------- | -------------------- | --------- |
| Simple         | other types          | unification          | ML        |
| Tag indices    | a type-level tag     | unification          | GADTs     |
| Size indices   | sizes, by equality   | unification          | Futhark   |
| Indexed        | linear arithmetic    | a decision procedure | DML, ATS  |
| Refinement     | predicates on values | an SMT solver        | Liquid H. |
| Full dependent | any term             | evaluation           | Agda      |

Each row admits more and costs more. Faun has the second row. The third is
the one worth an experiment: a size is one more kind of type variable,
unified like a type, inferred like one, and erased. It needs no solver, so
checking time and error messages stay what they are. It covers lists that
must have one length, matrix dimensions and data of a fixed size, but not
the length of two lists joined, which is a sum.

### What could they give?

- **Lookups that cannot miss.** A lookup whose index is shown to be below
  the length could return the element and not a `Result`, with no check
  when the program runs.
- **Lengths that must agree,** rejected where the lists are built and not
  quietly cut short.
- **Fixed-size data stored flat.** The compiler already finds such a length
  by shape. With an index, a program could rely on it and not hope that the
  analysis found it.
- **Nothing at run time.** An index is erased.

### What would they cost?

- **Signatures.** Indices must be written somewhere. Inferring them in
  general is not decidable, and Hindley–Milner's guarantee of one most
  general type does not survive arithmetic. Faun's signatures are optional
  today, and that is the first thing at risk.
- **A solver in the checker.** Linear arithmetic is decidable but not cheap
  in the worst case, and its failures read as "could not show
  `m + n = k`" about a program that may be right. Rust's arithmetic on
  const generics has stayed unstable for years.
- **A second language.** Index variables, their arithmetic and their rules
  are a sublanguage a reader must know to read a library, even if most
  programs never write one.
- **Interaction with the rest.** Rows, `where` bounds and monomorphization
  were designed without indices, and every rule that unifies types would
  have to know about them.

### What must be true before Faun adopts them?

- Indices are inferred in ordinary code: a program that never writes one
  reads and checks as it does today, and signatures stay optional.
- Checking stays within its time goal on the example programs.
- Indices erase, so no program gets slower or larger.
- An error names the fact that failed in the program's own terms, never a
  solver's.
- Real programs get shorter or faster: fewer `Result`s from lookups, fewer
  checks when they run, or data stored flat that is boxed today.

## Rationale

### Why no dependent types?

Most code does not want them. Lean and other provers are making real
progress on proving mathematics, and that is where a proof is the product.
In ordinary software the product is the program, and a proof is a cost
paid next to it.

What people want from a type system in ordinary code is a short program
that says enough of its business rules and domain invariants to be checked.
Concise code is easier to review. A dependent signature is a second program
that a reviewer must also read, and it is often longer than the first.

Requirements also change constantly. A program whose types carry proofs
must be re-proved each time a rule changes, so every change costs two
edits, and the second is often the harder one. That slows iteration.

There is no visible demand. LLMs can now write proofs for general-purpose
languages, yet teams are not bringing proofs into their codebases or
treating them as a selling point. Even with proofs cheaper, nobody seems
to want them outside mathematics.

Concision, simplicity and speed of iteration are better goals for ordinary
software, and dependent types run against all three. Leaving them out also
keeps checking decidable, inference complete and the compiler fast.

The cost is that an invariant a type cannot state is checked by a test, a
`Result` or a module boundary.

### Why not let an LLM write the proofs?

Cheap proofs remove only one of the costs above. The type a proof returns
to is still written, read and reviewed by people, and it is the type that
says what was proved. The proof still breaks when a requirement changes,
and the checker still has to evaluate it. If demand appears, the question
can be reopened with evidence.

### What would they cost the language?

An experiment built five small dependent cores with Faun's surface: a
predicative Martin-Löf type theory, quantitative type theory, and cores
inspired by CDLE, BendTT and observational type theory
([benburk/toy-type-theory](https://github.com/benburk/toy-type-theory)).
Every one needed syntax Faun does not have: universes, dependent binders,
quantities, erasure markers. Even the identity function needs them.

Every core also excludes general recursion, since a checker that normalizes
terms must know they stop. One core cannot define addition, and another
defines it through an eliminator and a separately declared motive, where
Faun's is two clauses.

### What would they cost the checker?

To decide whether two dependent types are equal, the checker normalizes
the terms in them: it runs the program.

That collides with two of Faun's decisions. Termination is not checked
([totality](totality.md)), so a term in a type may never return, and the
checker would hang on it. The only defence is a budget, and two of the toy
checkers have exactly that: a node budget on normalization, which their
READMEs say can reject valid programs. And checking a small program in
under 10 ms is a goal. A checker that runs user code has no bound on its
own time.

### Why not refinement types?

Refinement types, as in Liquid Haskell, attach a predicate to a type and
pass the obligations to an SMT solver, so no proof is written. They are the
cheapest dependent form, and the route systems languages take toward proof.
That route earns its cost where the language would otherwise allow a memory
error, so every proof buys safety. Faun removes those hazards by design: no
pointers, and no partial operations.

They still put predicates in signatures, which Faun keeps optional, and
still need re-stating when a rule changes. A solver's time is hard to
predict, and its failure reads as a type error the user cannot argue with.

The cost is that the common cases return a result where a refinement would
give a compile error: division by zero is zero, and a program that meant
something else is wrong at run time. The recourse is an `expect` test, or a
`Result` the caller must match.

### Why not optional or gradual proofs?

A proof is never only local. A function whose type says its argument is
non-empty passes that obligation to every caller, and a library that
adopts proofs pulls them into each program that uses it.

Optional proofs also do not keep the language small. Every reader must
still know the proof syntax to read a library, and the checker must still
normalize terms wherever proofs appear. [Totality](totality.md) rejected
a `partial` marker for the same reason: it keeps the cost and adds a word
to the language.

### Is checked structure not exactly what an LLM writing code wants?

It is the strongest argument for indexed types: a tool that rejects a wrong
program reports to an agent what to fix. Faun already gives that feedback
cheaply and with nothing written: exhaustive matching, closed tag rows,
linear resources and types inferred everywhere. An index earns a place only
if it catches mistakes these do not, in programs people would otherwise
write.

### Why keep indexed types open at all?

Because unlike full dependent types they need not run the program, need
not touch termination, and at the size-equality tier need no solver. The
cost could be small, and the benefit is concrete: lookups without a
`Result`, and lengths checked where data is built.

## Related

- [Types](types.md): what the type system is, and why it stops at HM
- [Totality](totality.md): what a total language would allow types to do,
  why termination stopped being checked, and the 10 ms goal
- [Computation](computation.md): why termination is not checked
- [Pattern matching](forms/pattern-matching.md): exhaustive matching
- [Collections](values/collections.md): the lookups and lists that indices
  would describe
- [Numbers](values/numbers.md): division by zero, word ranges
