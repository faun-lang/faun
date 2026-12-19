# Tags

A tag is a capitalised word naming one case of a value: `Ok`, `Empty`,
`NotFound`, `Circle(r)`. This note owns the two kinds of tag, structural and
nominal, the rows that structural tags form, which words a module's
constructors own, and how a module keeps its constructors to itself.

## Structural tags

A capitalised word that no constructor of the module owns is a structural
tag ([ownership](#which-constructors-own-a-word)).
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
- **A row may write `*` last**, as a record does: `[A, *]` is `A` and any
  other tags the caller's row has. Where the `*` may be written follows
  the record's rule: only where the definition receives a value from its
  caller ([records](records.md#records-and-their-types)). The body must
  destructure the row with a catch-all, may name only the tags the row
  writes, and cannot compare or print it.
- **A result written `_`** is inferred, so a definition can return the row
  it was passed or leave the row to its `?`s.
- **A closed row has `equals` and `inspect`** without declaring them.

## Nominal types

A capitalised `:` declaration creates a type and its constructors, `Light :
[Low, High]`. `Email : Str` is short for
`Email : [Email(Str)]`, and the two are one declaration: either is written
`Email("a@b.c")`, and either reads a wrapped record's fields through it. A constructor belongs to its type, so two types may declare
the same word. A nominal type never unifies with a structural row of the
same shape. Its methods and derived members are in the type's block
([methods](../forms/methods.md)).

## Which constructors own a word

1. **A constructor that a module declares, or imports with `T.*`, owns its
   word throughout the module.** There the word is never a structural tag.
   Every module imports the prelude's `Bool.*`, `Order.*` and `Result.*`, so
   `True`, `Lt` and `Ok` are constructors everywhere. A wrapper's name,
   `DateTime(…)`, is its constructor wherever the wrapper is declared or
   imported with `.*`. Importing `{Light}` alone brings no words.
2. **A word that two or more constructors own is written with its
   type's name.** Where a module sees `Match.Failed` and
   `ParsedArg.Failed`, a bare `Failed` outside their blocks is an error
   that names both, with help to write `Match.Failed` or
   `ParsedArg.Failed`. No type, signature or use picks one.
3. **Any other capitalised word is a structural tag.** An alias owns no
   words, so `Line = [Line(List(U8)), End]` keeps its tags structural.
4. **`Type.Ctor` names a constructor outright**, in expressions and
   patterns. Inside a type's block, its examples included, a word the type
   declares is its own constructor.

A module that owns `NotFound` cannot write the structural tag `NotFound`.
Where a row is expected, such a word is an error whose help is to rename
the constructor, or, for a type with no methods, to make it an alias of a
row. A structural tag spelled like a constructor that the module could
import but has not is reported with the import that brings it.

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

### Why does a module's constructor own its word?

So a word has one meaning in a module, read from the top of the file: its
declarations and its imports' `.*`. A reader does not need to know a
position's type to read a tag, and a definition means the same whether or
not it has a signature.

Faun first read a word by its position: a row took the tag, a declared
type the constructor, and a word nothing decided took the one declaration
that claimed it. That default let declarations act at a distance. Once
`Light` declared `Low`, an unsigned `glow(_) -> Low` returned a `Light`,
and a caller that wanted the row `[Low, Other]` was rejected. Declaring a
type changed what code below it meant, silently, and a value that was only
printed or compared changed with no error at all. Under ownership, a
declaration can only make code an error, never change its meaning.

The cost is that a module cannot use one word both ways. That collision is
loud, and it usually means an error type was declared where a row belongs:
errors are structural rows, named by an alias where they need a name
([why both](#why-both-nominal-and-structural-tags)). Ori owned words the
same way and also forbade two types in a module one word, so its
constructors carried their type's name, `MatchFailed`, `ParsedAbsent`.
Faun lets two types declare one word and has the module write the type's
name, `Match.Failed`.

### Why is a word two types own never chosen by its uses?

So a reader can tell what a word builds without inferring the definition
around it. Were the types a word's uses expect to choose its owner, `x =
Failed(m)` would be a `Match` or a `ParsedArg` according to a call several
lines below, and adding or removing a signature elsewhere could change
which. `Match.Failed` says it where it is written, and it is the form the
error suggests. A word one type owns needs no name, since nothing is left
to choose, and inside a type's block its own words are its own, since the
block says which type is meant.

The cost is the type's name at each use outside the block, including a
pattern whose matched value's type is already known. A type that owns a
prelude word, such as a `Json` with `True`, pays it at every `True`.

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
`equals` or `inspect` for the row, as a record with `*` has none.

The cost of `*` is one more thing a reader of a parameter must notice.
Wrapping a producer's row in a tag with a variable payload,
`[TimedOut, Inner(e)]`, is still how a program keeps provenance.

### Why may `*` be written only where a value comes in?

A written result row is already closed for the body and open to callers. A
`*` there would let the caller choose tags that the definition cannot know
and so cannot return, while `Nat -> [A, *]` reads as if the definition may
return more. The rest of the reason is a record's
([records](records.md#why-may--be-written-only-where-a-value-comes-in)).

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
- **2026-12-17:** a constructor that a module declares or imports with
  `.*` owns its word throughout the module. Before, a row position read a
  claimed word as a structural tag, and a word nothing decided took the one
  declaration that claimed it.
- **2026-12-18:** a word that two or more constructors in scope own became
  an error wherever it is written bare. Before, the types its uses in its
  definition expected chose between the owners.
- **2026-12-19:** where a row's `*` may be written came to be checked
  after aliases are expanded, in signatures with `_`, and in `where`
  bounds, and each `*` in a signature with `_` became a rest of its own,
  which the body can neither fill nor join with another. Before, an alias
  with `*` could be a result's type, `_` anywhere in a signature let any of
  its rows write `*`, and a bound could pass a row with `*`.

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
