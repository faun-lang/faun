# Tags

A tag is a capitalised word naming one case of a value: `Ok`, `Empty`,
`NotFound`, `Circle(r)`. This note owns the two kinds of tag, structural and
nominal, the rows that structural tags form, how a word that could be either
is resolved, and how a module keeps its constructors to itself.

## Structural tags

A capitalised word that no visible declaration claims is a structural tag.
It exists by being written: it belongs to no module, needs no import, and is
identified by its spelling and its payload types. The standard list's
`first` is one:

```ruby
first : List(a) -> Result(a, [Empty])
first([]) -> Err(Empty)
first([head, *_]) -> Ok(head)
```

`[Empty]` is a variant row: a set of tags, each with its payload types. Rows
are row-polymorphic: while a type is inferred, it may be "these tags, and
any others joined to them". Where two rows meet, unification joins them into
one row with the tags of both:

```ruby ignore
MyError = [NotFound, SomethingElse]
AnotherError = [Blah, NotFound]

cat : Nat -> Result(Nat, MyError)
dog : Nat -> Result(Nat, AnotherError)

foo : Nat -> Result(Nat, [Blah, NotFound, SomethingElse])
foo(n) -> (
  x = cat(n)?
  y = dog(n)?
  Ok(x + y)
)
```

Each `?` adds its producer's failure tags to the result's row, and the two
`NotFound`s are one tag. There is no umbrella type and no conversion. The
same word may carry different payloads in rows that never meet. Where they
meet, the payloads must unify: joining `[Invalid(Nat), Missing]` with
`[Denied, Invalid(Str)]` is rejected.

A caller that needs to know which producer failed wraps each at the join.
A tag may be passed as a callback for this:

```ruby ignore
combined(n) -> (
  x = cat(n).map_err(CatFailure)?
  y = dog(n).map_err(DogFailure)?
  Ok(x + y)
)
```

### Closed and open

A row written in a signature is closed for the body and open to callers.
The body may return only those tags: `first([]) -> Err(Nope)` under
`[Empty]` is rejected. A caller may still join `first`'s row with its own,
as `?` does. A test joins nothing: `xs.first() is Err(Emtpy)` is rejected,
since no value of the row has that tag, and so is `xs.first() ==
Err(Emtpy)`. A row in a parameter is what the definition handles, and stays
closed. Clauses or arms that destructure a row with no catch-all close it
too, so after `f(A) -> 1` and `f(B) -> 2`, the call `f(C)` is rejected.

A parameter's row may write `*` last, as a record does: `[A, *]` is `A` and
any other tags the caller's row has. The body must destructure it with a
catch-all, may name only the tags the row writes, and cannot compare or
print it:

```ruby
describe : [NotFound, Denied(Str), *] -> Str
describe(NotFound) -> "missing"
describe(Denied(who)) -> "denied to ${who}"
describe(_) -> "failed"

expect describe(Denied("ada")) == "denied to ada"
expect describe(TimedOut) == "failed"
```

Without `*`, `describe(TimedOut)` is rejected, whatever catch-all the
clauses have. The same applies to the row a callback parameter returns. A
`*` is rejected in a result's row, in the parameter of a callback, and in a
declared type. To return the row it was passed, a definition writes its
result as `_`. A signature may also write `_` for a row it leaves to its
`?`s: `parse_pair : (Str, Str) -> Result((Nat, Nat), _)`.

A closed row has `equals` and `to_str` without declaring them. Two values
are equal where they are one tag with equal payloads, and a tag is written
as its name followed by its payloads: `Invalid(3)`.

## Nominal types

A capitalised `:` declaration creates a type and its constructors:

```ruby
Light : [Low, High]
Tree(a) : [Leaf, Node(Tree(a), a, Tree(a))]
Email : Str
```

`Email : Str` is short for a type with one constructor, `Email(Str)`. A
constructor belongs to its type, so `Match` and `Parse` may both declare
`Failed`. A nominal type never unifies with a structural row
of the same shape. Methods, and the derived `equals`, `cmp`, `to_str` and
`hash_into`, are in the type's block ([methods](../forms/methods.md)).

## Resolution by position

The type of its position decides how a word that a visible declaration
also claims is read. A position that expects a row takes the structural
tag. A position that expects a nominal type takes that type's constructor.
One clause can use both:

```ruby
Light : [Low, High]

lift : [Low, Found(Nat)] -> Light
lift(Low) -> Low
lift(Found(_)) -> High
```

The pattern's `Low` is the row's tag, since the parameter is a row. The
body's `Low` is `Light`'s, since the result is a `Light`.

Where nothing decides, a word one declaration claims takes that declaration.
A word several declarations claim is an error:

```text
error: constructor `Failed` is ambiguous here
  = note: more than one type has it
  = help: name the type: `Match.Failed` or `Parse.Failed`
```

`Type.Ctor` names a constructor directly, in expressions and patterns:
`describe(Mode.Read) -> "read only"`. Inside a type's block, a bare word the
type declares always means its own constructor.

## Constructor visibility

A module always sees its own constructors. Its export list decides what
importers see ([modules](../forms/modules.md)):

- `export {T}` publishes the type and its methods, and keeps construction
  and matching inside the module.
- `export {T.*}` publishes the constructors too, and an importer may then
  take one alone: `import std.host {Read}`.

A sealed type cannot be forged. Outside the module, `Email("x")` can only be
a structural tag, which no `Email` parameter accepts. Qualifying does not
help: `Failure.NotFound` is rejected outside a module that exports only
`Failure`.

## Data contains no functions

No payload, structural or nominal, may contain a function:

```text
Bad : [B((Nat -> Nat))]
error: constructor `B` cannot contain a function
  = note: a function can only be called or passed as an argument
```

What a function may do is in [functions](functions.md).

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
