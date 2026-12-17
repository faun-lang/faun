# Tags

A tag is a capitalised word naming one case of a value: `Ok`, `Empty`,
`NotFound`, `Circle(r)`. This note owns the two kinds of tag, structural and
nominal, the rows that structural tags form, how a word that could be either
is resolved, and how a module keeps its constructors to itself.

## Structural tags

A capitalised word that no visible declaration claims is a structural tag.
It exists by being written: it belongs to no module, needs no import, and is
identified by its spelling and its payload types. A declared type's name is
claimed too, so `x = Shape` is an error whose help gives a constructor,
`Shape.Circle`; an alias's name is not, since its row may hold a tag of that
name, as `Line = [Line(List(U8)), End]` does.

- **A variant row** is a set of tags, each with its payload types,
  `[Empty, Invalid(Nat)]`. Where two rows meet, unification joins them into
  one row with the tags of both. Each `?` adds its producer's failure tags
  to the result's row, with no umbrella type and no conversion.
- **A word in two rows that meet** is one tag, and its payloads must
  unify. Joining `[Invalid(Nat), Missing]` with `[Denied, Invalid(Str)]`
  is rejected.
- **A row written in a signature** is closed for the body and open to
  callers. The body may return only those tags. A caller may join the row
  with its own.
- **A test or a comparison joins nothing.** `xs.first() is Err(Emtpy)` is
  rejected, since no value of the row has that tag.
- **A row in a parameter** is what the definition handles, and stays
  closed. Clauses or arms that destructure a row with no catch-all close it
  too.
- **A parameter's row may write `*` last**, as a record does: `[A, *]` is
  `A` and any other tags the caller's row has. The body must destructure it
  with a catch-all, may name only the tags the row writes, and cannot
  compare or print it. A `*` is rejected in a result's row, in the
  parameter of a callback, and in a declared type.
- **A result written `_`** is inferred, so a definition can return the row
  it was passed or leave the row to its `?`s.
- **A closed row has `equals` and `to_str`** without declaring them.

## Nominal types

A capitalised `:` declaration creates a type and its constructors, `Light :
[Low, High]`. `Email : Str` is short for
`Email : [Email(Str)]`, and the two are one declaration: either is written
`Email("a@b.c")`, and either reads a wrapped record's fields through it. A constructor belongs to its type, so two types may declare
the same word. A nominal type never unifies with a structural row of the
same shape. Its methods and derived members are in the type's block
([methods](../forms/methods.md)).

## Resolution by position

The type of its position decides how a word that a visible declaration
also claims is read. A position that expects a row takes the structural
tag. A position that expects a nominal type takes that type's constructor.
Where nothing decides, a word one declaration claims takes that
declaration, and a word several declarations claim is an error.
`Type.Ctor` names a constructor directly, in expressions and patterns.
Inside a type's block, a bare word the type declares always means its own
constructor, as a field read there of a value of unknown type means its own
field ([records](records.md)).

## Constructor visibility

A module always sees its own constructors. Its export list decides what
importers see ([modules](../forms/modules.md)): `export {T}` publishes the
type and its methods and keeps construction and matching inside the module,
and `export {T.*}` publishes the constructors too. A record wrapper's
fields follow its constructor ([records](records.md)), and an import or a
re-export cannot write `T.*` for a type its module exports as `T`.

A sealed type cannot be forged. Outside the module, `Email("x")` can only be
a structural tag, which no `Email` parameter accepts. Qualifying does not
help: `Failure.NotFound` is rejected outside a module that exports only
`Failure`.

## Data contains no functions

No payload, structural or nominal, may contain a function. What a function
may do is in [functions](functions.md).

## Rationale

### Why both nominal and structural tags?

Structural rows describe results that flow between functions. A caller may
add a failure to the row without anyone's permission, and no one asks whose
`Missing` a value is. The host's errors show it: `ReadError`, `WriteError`
and `OpenError` are rows of only what each operation can fail with, and `?`
joins them where a program uses several. Nominal types are for things:
values with methods, with laws the compiler checks against the block (a
type with `cmp` takes its `equals` from it), and, when the constructors are
sealed, with a guarantee such as `Str`'s valid UTF-8.

The cost is two kinds of identity to learn. A structural value of the same
shape is never accepted as a nominal one, which is the point of a seal and
also what a newcomer trips on first. Use the structural form by default.
Declare a type when it needs methods or laws, and seal it when it needs a
guarantee.

### Why resolve a tag by its position?

The information is already there, and numerals and methods already resolve
this way. A clause's parameter types and its result type say which type
each tag position expects before the word is read.

Ori first resolved by declaration: a declared constructor took its word
everywhere in the module. A module using `Absent` in structural rows could
not declare a type with an `Absent` case, and two types in a module could
not both have a `Failed`, so constructors carried their type's name,
`MatchFailed`, `ParsedAbsent`. Faun's clap library declares `Failed` in
both `Match` and `ParsedArg`, and shares `Absent` with its rows. The cost
is that a reader must know a position's type to read its tag. The one real
ambiguity is an error, not a guess.

### Why does a word nothing decides take the declared reading?

Faun checks each definition once, so an unsigned definition cannot be one
type's constructor for one caller and a row's tag for another. Ori deferred
such a tag to each caller as a bound. Taking the declared reading keeps an
unsigned definition's meaning the one a reader of the module would guess.

The cost: once `Light` declares `Low`, an unsigned `glow(_) -> Low` returns
a `Light`, and a caller expecting the row `[Low, Other]` is rejected.
Declaring a type can therefore change what an unsigned definition below it
means. A signature on `glow` is the recourse.

### Why may a row write `*`?

Without it, a signature could not say that clauses with a catch-all take
any tag. `f : [A] -> Nat` with `f(A) -> 1` and `f(_) -> 0` rejected a
caller's `f(C)`, so such a definition had to stay unsigned. Inference also
creates open rows, and messages print them, so a signature could not write
a type the compiler showed. Ori had no written tail, on the view that "at
least these tags" is a promise about a catch-all clause and not a fact
about a type.

`*` means what it means in a record: a rest the caller chooses, never
named, each `*` separate. The body therefore knows nothing about the rest.
It needs a catch-all, it may name only the written tags, and it has no
`equals` or `to_str` for the row, as a record with `*` has none.

The cost of `*` is one more thing a reader of a parameter must notice.
Wrapping a producer's row in a tag with a variable payload,
`[TimedOut, Inner(e)]`, is still how a program keeps provenance.

### Why is `*` rejected in a result's row?

A written result row is already closed for the body and open to callers. A
`*` there would let the caller choose tags that the definition cannot know
and so cannot return, while `Nat -> [A, *]` reads as if the definition may
return more. The same applies to the row a definition passes to its
callback. An alias may write `*` and be used as a result, because the same
alias may be a parameter's type. The recourse for returning a row unchanged
is a result of `_`.

### Why is `*` rejected in a declared type?

A declared type's tags are its own. With a `*`, the type would contain a
rest that no one chose. The same applies to a record with `*` inside a
constructor.

### Why can't a test name a tag its value cannot have?

A result's row is open so that a caller can join it with others. A test
used that openness too, so `status(n) is Dnoe` added `Dnoe` to the row and
was never true. A misspelled tag is a tag, so nothing else could find it.
A comparison follows the same rule, since `status(n) == Dnoe` is never true
either.

The cost is a gap. A row that is still being inferred is not checked: a
parameter's without a signature, or a recursive definition's before its
other clauses are read. Such a test may still name a tag no value has.

### Why can exports hide constructors?

So a module can promise something about every value of a type. Only
`parse_email` builds an `Email`, so every `Email` was checked. Only the
target builds a `Host` or a `File`, so a program cannot forge authority or a
descriptor ([effects](../forms/effects.md)). Visibility does not reserve a
spelling: outside the module, the same word is a structural tag that no
parameter of the sealed type accepts.

### Why not mark visibility at the declaration?

There are three named forms: the transparent alias (`=`), the open nominal
type (`:` with `T.*`) and the sealed one (`:` with `T`). Two declaration
operators cannot name three things, and the export list is where a reader
already looks for a module's contract. The cost is that an importer cannot
match a sealed type. It uses the methods the module exports.

### Why can't data contain functions?

Faun's functions are second-class. A definition taking a function is
compiled once for each set of callbacks it is passed, so every call of a
parameter is a direct call, and no closure exists at run time
([functions](functions.md#why-are-functions-passed-but-never-stored)). A
function stored in a constructor would outlive the call that knows what it
is, and would need a closure: a code pointer, captured values and an
indirect call.

Ori's reason was its totality checker: a recursive type containing a
function of itself lets a program recurse with no recursive call in sight.
Faun does not check termination, so only the representation reason remains.
The cost is that a table of handlers or a strategy cannot be data. The
recourse is data that says what to call. The rock-paper-scissors arena
declares its players as a sum, `Bot : [AlwaysRock(AlwaysRock), ...]`, each
constructor carrying a bot's state, and `Bot`'s methods forward to each
bot's own.

## History

- **2026-11-21:** a row may write `*`.
- **2026-12-06:** a result's row may no longer write `*`, and a test or a
  comparison may no longer name a tag that its value cannot have.
- **2026-12-16:** a sealed record's fields became private to its module,
  and `T.*` is rejected for a type exported as `T`.
- **2026-12-17:** a declared type's name stopped being a structural tag
  where it is used as a value. Before, `x = Str` was the tag `Str`.
- **2026-12-17:** `T : X` and `T : [T(X)]` became one declaration, written
  alike and reading a record's fields through alike.

## Related

- [Records](records.md): the other row, read by field, whose `*` a tag
  row's follows
- [Types](../types.md): inference, rows in general, and `where` bounds
- [Methods](../forms/methods.md): type blocks, derived members, and
  forwarding from a sum
- [Pattern matching](../forms/pattern-matching.md): coverage, which is what
  closes a row
- [Modules](../forms/modules.md): export lists and imports
- [Functions](functions.md): what a function may and may not be
