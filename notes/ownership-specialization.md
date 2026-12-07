# Specializing by ownership

A Faun program never says whether an argument is borrowed, owned or copied,
nor whether the result of a function is new. The compiler infers those
facts. This note is a design, written on 2026-11-19, for inferring them per
call and not per definition: compiling a definition once for each way its
arguments and its result are shared, as monomorphization compiles a generic
definition once for each type. Nothing here is built. What the compiler
does today is owned by [memory](machine/memory.md).

## The idea

A definition is written once, and the compiler specializes it along three
axes:

| Written once               | Compiled as                           |
| -------------------------- | ------------------------------------- |
| a generic definition       | a definition per concrete type        |
| a `Nat`                    | a word, where its range fits one      |
| a definition taking a list | code per way its arguments are shared |

The first two are built ([types](types.md#specialization),
[ranges](machine/ranges.md)). The third is this note.

An argument that has a count can reach a function in three ways:

- **Borrowed:** the caller keeps its claim, and the function only reads the
  value.
- **Owned and unshared:** the caller passes its claim, and nothing else has
  one, so the function may write the value where it lies.
- **Owned and perhaps shared:** the caller passes a claim, but something
  else may have one too, so a write must copy first.

A result is either **new**, with no claim on it but the caller's, or
**perhaps shared**, as an argument returned unchanged may be.

A version passed an unshared value would write in place with no test. A
version passed a shared one would copy or borrow, also with no test. A
caller passed a result known to be new would write it in place in turn.

The programmer writes nothing. The source is the same whatever the
ownership, and the copies are the compiler's, as a `Nat` becomes a word
that no one declared small.

## The gap today

The compiler decides ownership once per definition:

- **Borrowed or owned** is one fact per parameter. Every caller passes the
  parameter the same way.
- **A write in place** is decided as the program runs, by a test of the
  buffer's count. The test is a load, a comparison and a branch for
  elements that contain no counts, and a call of a routine for elements
  that do.
- **A buffer is known to be unshared** only inside one function, only for
  elements that contain no counts, and only for replacing an element.
  Adding to either end and joining test every time.

So no parameter and no result of a call is ever known to be unshared: the
analysis stops at the edges of a function. A function passed a buffer that
it rewrites tests the count at every write, whatever its callers have, and
a caller passed a buffer that the function just built tests again.

Two things already specialize by ownership in effect. Barb inlines a small
definition into its caller, and the inlined body is analysed with what the
caller knows. The gap is what is too large or too recursive to inline. And
a walk that copies its buffer once on entry if it is shared, and never
tests after, is a specialization in miniature.

Ranges are also one fact per definition: a definition starts from what
every call passes it, joined ([ranges](machine/ranges.md#the-domain)). The
precedent for a copy per call is Barb's specialization by known values. A
recursive definition whose callers pass different constants gets a copy for
each, at most four, only below a size, and only where the copy decides a
match that the original could not. Copies by ownership would need the same
three limits.

## What it would add

Each call site would know how it shares each argument: whether the call is
the argument's last use, and whether the value is unshared there. A
function would be compiled once per combination that its callers need,
among the parameters whose mode changes what the function does:

- **A version for unshared arguments** writes them in place with no test
  and has no copying branch, so it is smaller.
- **A version for arguments the caller keeps** borrows them. The caller
  neither retains before the call nor releases after, and a write in the
  function copies without a test.
- **Where nothing is known,** the version is the one compiled today. A call
  site that the analysis cannot read loses nothing.

Results come second, and are the first thing to build. A function that
returns a buffer it built or wrote in place on every path returns an
unshared one, and its callers' writes need no test. That is one fact per
definition and needs no copies. Copies are needed only where the result's
ownership follows an argument's:

```ruby ignore
bump(counts, at) -> counts.put(at, counts.get(at).ok_or(0) + 1)
pad(xs, n) -> if xs.len() >= n then xs else pad(xs.append(0), n)
```

`bump` returns an unshared buffer whatever it is passed, since a
replacement writes one or copies one. `pad` returns its argument where that
is already long enough, so its result is new only in the version passed an
unshared one.

Recursion closes quickly. A version passed an unshared buffer passes one on
when it calls itself. A version passed a shared buffer copies at its first
write, and then calls the version for unshared buffers. So two versions
cover a function that calls itself.

## What it would cost

- **Code size.** Each version is a copy of the function through the machine
  tier and the target. A version with no copying branch is smaller than the
  original, so whether a program grows must be measured.
- **Compile time.** Each version is lowered, legalized and emitted again,
  and the machine tier is most of what a compile spends beyond the standard
  library.
- **A cap.** Versions multiply with the types and callbacks already
  specialized, and with each parameter whose mode matters. A version would
  be compiled only for a parameter that some write in the function reads,
  and kept only where it removes a test or a copy.
- **Fields.** A list read from a field of a record has the record's claim
  too, unless the record dies there. The analysis that knows a buffer is
  unshared does not follow a value through a cell. So a list carried in a
  record, as state often is, would still be tested.
- **Elements that contain counts.** Writing over such an element releases
  its count, which a routine does. A version for those buffers saves the
  test but not the call.
- **Reading the output.** `faun emit target` would show several versions of
  a function, which need names that say which call takes which.

## Measuring first

What the tests and copies cost is not known, and the test is cheap: a load,
a comparison and a branch that a processor predicts well. So the work
starts by counting, in the suite and the probes, before any version is
compiled. The machine IR's evaluator already counts calls and bytes stored
and could count these without a target:

1. **Every count test executed,** by the write it guards, and whether it
   found the buffer unshared.
2. **Every copy those tests made,** and its bytes. A copy made because a
   caller still has a claim is required. A copy made because the analysis
   could not see that the value was unshared is what this design removes.
3. **Every retain and release at a call** of an owned parameter, where the
   caller keeps the argument.
4. **Where each one is:** in a recursion or in code run once, and its share
   of the program's instructions.
5. **Which of them one fact per definition removes,** and which need
   versions.

The baseline profile of n-body spent 8% of its time releasing and 36%
allocating
([memory](machine/memory.md#why-reference-counting-and-not-a-tracing-collector)).
Step 1 would say how much of that is tests at the edges of functions. If
the remaining tests are outside hot code, or the facts per definition
remove most of them, the versions are not worth their code and only the
facts are built.

## Related work

Lean 4 (Ullrich and de Moura, "Counting Immutable Beans", IFL 2019) and
Koka (Perceus, PLDI 2021) infer one convention per parameter per function
and test the rest as the program runs, as Faun does today. Mojo, Linear
Haskell and Clean write ownership in the source or in the type. Swift's
optimizer specializes a function's signature from owned to borrowed, and
Roc's alias analysis, Morphic, updates in place what it proves unshared.
Those two are the nearest to this note. We have not checked how far Roc's
shipped compiler goes.

What would be Faun's own is the combination: ownership as a parameter that
no program writes and no type shows, inferred and specialized on as a type
or a range is, for results as well as arguments.

## Rationale

### Why specialize, and not let a program say how it shares a value?

A program cannot see the difference
([memory](machine/memory.md#why-is-writing-in-place-invisible-to-a-program)).
A value cannot change, so whether a write is in place shows only in time. A
mode written in the source would be a promise about speed that the types
then carry everywhere, as Mojo's conventions and Clean's uniqueness types
do. The compiler already knows at each call whether the call is an
argument's last use, because it places the counts.

The cost is the one memory names: a program's speed depends on facts it
does not write. The recourse is `faun emit target`.

### Why not one fact per definition, and stop there?

One fact per definition is where to start. A result known to be new, and a
parameter that every caller passes unshared, remove tests with no copies.

It stops where callers differ. A function called both with an unshared
buffer and with one its caller keeps must test, so the many callers that
could write in place pay for the few that cannot. Monomorphization faced
the same choice for types, between a boxed uniform representation and a
copy per type, and chose copies.

## Open questions

- Whether counting the tests finds enough in hot code to build versions at
  all, or only the facts per definition.
- Whether a version should be keyed by every parameter's mode, or only by
  the parameters that a write in the function reads.
- Whether ranges should be specialized per call in the same pass, since
  both are facts that a caller knows and a callee joins.
- How versions should be named in `faun emit` output.

## Related

- [Memory](machine/memory.md): counts, borrowed and owned parameters, and
  writing in place, as built
- [Types](types.md#specialization): monomorphization, and the programs it
  rejects
- [Ranges](machine/ranges.md): what a number can be, one fact per
  definition
- [Architecture](machine/architecture.md): the tiers, and why the whole
  program is compiled at once
