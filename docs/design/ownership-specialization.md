# Specializing by ownership

A Faun program never says whether an argument is borrowed, owned or copied,
nor whether the result of a function is new. The compiler infers those
facts once per definition. This note owns a design for inferring them per
call: compiling a definition once for each way its arguments and its result
are shared, as monomorphization compiles a generic definition once for each
type. Nothing here is built. What the compiler does today is owned by
[memory](../compiler/memory.md).

## The idea

A definition is written once, and the compiler specializes it along three
axes:

| Written once               | Compiled as                           |
| -------------------------- | ------------------------------------- |
| a generic definition       | a definition per concrete type        |
| a `Nat`                    | a word, where its range fits one      |
| a definition taking a list | code per way its arguments are shared |

The first two are built ([types](../language/types.md#specialization),
[ranges](../compiler/ranges.md)). The third is this note.

An argument that has a count can reach a function borrowed, owned and
unshared, or owned and perhaps shared. A result is either new or perhaps
shared. Today each parameter has one of those facts for every caller, and
whether a buffer is unshared is tested as the program runs, so the analysis
stops at the edges of a function.

With a version per combination that callers need:

- **A version for unshared arguments** writes them in place with no test
  and has no copying branch, so it is smaller.
- **A version for arguments the caller keeps** borrows them. The caller
  neither retains before the call nor releases after.
- **Where nothing is known,** the version is the one compiled today. A call
  site that the analysis cannot read loses nothing.
- **A result known to be new** lets the caller write it in place in turn.
  Where a function builds its result on every path, that is one fact per
  definition and needs no copies.

Recursion closes quickly. A version passed an unshared buffer passes one on
when it calls itself. A version passed a shared buffer copies at its first
write, and then calls the version for unshared buffers. So two versions
cover a function that calls itself.

The programmer writes nothing. The source is the same whatever the
ownership, as a `Nat` becomes a word that no one declared small.

## What it would cost

- **Code size.** Each version is a copy of the function through the machine
  tier and the target. A version with no copying branch is smaller than the
  original, so whether a program grows must be measured.
- **Compile time.** Each version is lowered, legalized and emitted again.
- **A cap.** Versions multiply with the types and callbacks already
  specialized, and with each parameter whose mode matters. Barb's copies by
  known values are limited in number, by size, and to where a copy decides
  something. Copies by ownership would need the same limits.
- **Fields.** A list read from a field of a record has the record's claim
  too, unless the record dies there. So a list carried in a record, as
  state often is, would still be tested.
- **Elements that contain counts.** Writing over such an element releases
  its count, which a routine does. A version for those buffers saves the
  test but not the call.
- **Reading the output.** The emitted code would show several versions of a
  function, which need names that say which call takes which.

## Rationale

### Why specialize, and not let a program say how it shares a value?

A program cannot see the difference
([memory](../compiler/memory.md#why-is-writing-in-place-invisible-to-a-program)).
A value cannot change, so whether a write is in place shows only in time. A
mode written in the source would be a promise about speed that the types
then carry everywhere, as Mojo's conventions and Clean's uniqueness types
do. The compiler already knows at each call whether the call is an
argument's last use, because it places the counts.

The cost is the one memory names: a program's speed depends on facts it
does not write. The recourse is reading the emitted code.

### Why not one fact per definition, and stop there?

One fact per definition is where to start. A result known to be new, and a
parameter that every caller passes unshared, remove tests with no copies.

It stops where callers differ. A function called both with an unshared
buffer and with one its caller keeps must test, so the many callers that
could write in place pay for the few that cannot. Monomorphization faced
the same choice for types, between a boxed uniform representation and a
copy per type, and chose copies.

### Why measure before building?

What the tests and copies cost is not known, and the test is cheap: a load,
a comparison and a branch that a processor predicts well. Lean 4 and Koka
infer one convention per parameter and test the rest as the program runs,
as Faun does today. If the tests are outside hot code, or the facts per
definition remove most of them, the versions are not worth their code and
only the facts are built.

## Open questions

- Whether counting the tests finds enough in hot code to build versions at
  all, or only the facts per definition. The count separates a copy that a
  caller's claim requires from one made because the analysis could not see
  that the value was unshared.
- Whether a version should be keyed by every parameter's mode, or only by
  the parameters that a write in the function reads.
- Whether ranges should be specialized per call in the same pass, since
  both are facts that a caller knows and a callee joins.
- How versions should be named in emitted code.

## Related

- [Memory](../compiler/memory.md): counts, borrowed and owned parameters, and
  writing in place, as built
- [Types](../language/types.md#specialization): monomorphization, and the programs it
  rejects
- [Ranges](../compiler/ranges.md): what a number can be, one fact per
  definition
