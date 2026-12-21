# Records

A record is a product of named fields, `{name: "Ada", age: 36}`. This note
owns records: their structural, unordered types, the open row `*`, field
reads, update, the members a record has without declaring them, and record
builders.

## Records and their types

- **A record and its type** are written the same way, fields between
  braces: `{name: Str, age: Nat}`. `{}` is the empty record and the unit
  value.
- **The type is structural.** No declaration is needed, two records with
  the same fields have the same type, and the order in which fields are
  written means nothing.
- **A closed record type** has exactly the fields it names. `{name: Str,
  *}` is open: a record with at least a `name`. The `*` stands for fields
  that only the caller knows, and it is never named.
- **A `*` may be written only where the definition receives a value from
  its caller**: in a parameter's type, in what a callback returns, in a
  parameter of a callback's own callback, and so on, each function type
  turning the direction around. A `where` bound is read as a callback,
  since the caller supplies it. Everywhere else the definition gives the
  value out, as in its result or in what it passes to a callback, and a
  `*` there is rejected where it is written. An alias may write `*`, and is
  rejected where it is used in a place that gives a value out. A tag row's
  `*` follows the same rule ([tags](tags.md)).
- **A declared type contains no record with `*`**, since its fields are
  given out by its patterns and field reads.
- **Each `*` a signature writes is a separate rest**, which the caller
  chooses, in a signature with `_` too. With `pick : ({x: Nat, *}, {x:
  Nat, *}, Bool) -> _`, `pick(a, b, c) -> if c then a else b` is rejected,
  since the two records may have different fields. A definition that
  returns a record it was passed writes its result as `_`.
- **A declared type's fields follow its constructor.** A module that
  exports `T.*` publishes the fields of `T`'s record, and one that exports
  `T` keeps them, as it keeps the constructor
  ([sealed and open types](tags.md#constructor-visibility)). Outside the
  module, a sealed type's fields cannot be read, copied by an update, or
  taken apart by a pattern. Its module exports methods for what callers
  need, such as a getter `count(c) -> c.count`, called as `p.count()`.
- **A wrapper's record is read through it.** `Point : {x: Nat, y: Nat}`
  is `Point : [Point({x: Nat, y: Nat})]`, so `p.x` reads the field of
  either. A type of one constructor named otherwise, or of more than one
  field, is not a wrapper, and its value is taken apart by a pattern.
- **A field read `v.name` reads a declared type's field where `v`'s type
  is known to be that type.** Where it is not, `v` is a record: `x_of(v) ->
  v.x` has the type `{x: a, *} -> a`, which a signature can write, and a
  `Point` passed to it is rejected, with help to give `x_of` a signature
  naming `Point`. No definition takes both a record and a declared type
  with a field. A method of that name never answers a read
  ([methods](../forms/methods.md#type-blocks)).
- **Inside a type's block, the type's own names are its own.** A bare word
  the type declares is its constructor ([tags](tags.md)), and a field read
  of a value whose type is not known reads the type's field where the type
  has one, so the getter `count(c) -> c.count` needs no signature. A read
  of a field the type lacks is a record's, as outside the block. A record
  passed where the block made the value its type is rejected:
  `Counter.count({count: 3})` is a type error.
- **An update `{x: e, *r}`** is `r` with `x` replaced. It adds no field
  and changes no field's type. Braces build a record, never a declared
  type, so a bare update copies a record.
- **A wrapper's constructor may copy the wrapper.** Where an update is the
  sole argument of a wrapper's constructor, its rest may be a value of
  that wrapper: with `p` a `Point`, `Point({x: 1, *p})` is a `Point` with
  `x` replaced. The rule is one step and structural. It applies only to an
  update written as the constructor's argument, so a bare `{x: 1, *p}` is
  rejected, with help to write `Point({x: 1, *p})`. A pattern still names
  the constructor, `Point({x, *}) = p`, and outside a sealed type's module
  this update copies no field, as no other form does.
- **A name whose type is not known where the update is written**, such as
  a lambda's parameter in
  `xs.fold(s, |s, x| Scheduler({queued: s.queued + x, *s}))`, is checked
  once the call it is passed to says what it is, so a wrapper there is
  copied by its constructor's update as a named one is. A bare update of
  such a name copies a record.
- **An update's field may be a path.** `{a.b: e, *r}` is
  `{a: {b: e, *r.a}, *r}`, with `r` evaluated once. One update replaces a
  field whole or in part, never both. Paths are for updates only, and a
  path does not go through a wrapper: where `r.pos` is a `Point`,
  `{pos.x: 5, *r}` is rejected, since its inner update is a bare one.

## Equality, text and hashing

A closed record has `equals`, `inspect` and `hash_into` without declaring
them. Each uses its fields' own, in the order of their names and never the
order written, so `{y: 2, x: 1}.inspect()` is `"{x: 1, y: 2}"`. So a record's
hash, layout and printed type do not change with code elsewhere in the
program or its libraries.

A record with `*` has none of the three. Its other fields are the caller's,
and comparing them would make a function's behaviour depend on fields its
signature says it does not know.

A record has no `cmp`, so `a < b` and sorting a list of records are
rejected, with help naming a key to order by instead. A declared type over
a record may derive `equals`, `inspect` and `hash_into`. It cannot derive
`cmp`, and writes its own ([methods](../forms/methods.md)).

## Record builders

`f.{a: x, b: y}` builds a record a field at a time with `f`, a function
that combines two values with a function, as `Result.map2` does.
`Result.map2.{width: Nat.from_str(w), height: Nat.from_str(h)}` is `Ok`
of a record of two numbers, or the first `Err`.

- **A builder is calls of its function.** `f.{a: x, b: y, c: z}` is
  `f(f(x, y, |a, b| {a, b}), z, |{a, b}, c| {a, b, c})`, with each field
  evaluated once, in the order written, before the first call. Any
  function those calls fit builds records, whatever its name:
  `Result.map2`, `List.map2`, which zips, and the command line's
  `Match.sequence`.
- **Fields are combined in the order written.** The first field is
  combined with the second, then the record so far with each field after.
  So of two `Err`s the one returned is the first written, and a command
  line's help lists its options in the order written.
- **A field named `_` is combined and left out.** Its value is passed to
  the function in its place, and the record has no field for it, so a
  builder that reads a separator or logs a step need not name it:
  `Logged.map2.{_: begin, a: first, _: end}` builds `{a}`. Only a
  builder's record has a field named `_`, and a builder may have several.
- **A builder is written in place.** Its record is written in braces after
  its function's `.`, with two fields or more and no base, and its function
  is a name or a path such as `Result.map2`. `f.name` reads a field, so a
  record held by a name is not a builder's.
- **A field of the wrong shape is reported as the field's,** as in
  `` field `height` is a `Nat`, not a `Result(_, e)` ``.

## Rationale

### Why are records structural?

Most records are shapes passed between a few functions: a runner's input,
an option's doc, a decoded line. Declaring a type for each would add a name
and a constructor to wrap and unwrap at every boundary. A structural record
needs neither, and a function reading `.name` accepts every record that has
one. Names also prevent the swap a positional product allows: `{width,
height}` cannot be passed as `{height, width}` by mistake.

The cost is that an error message names a shape and not a type. An alias
names the shape without creating a type, as the arena's
`Settings = {seed: Nat, rounds: Nat}` does. A declared type over a record
gives it methods and, if sealed, a guarantee.

### Why unordered, and why no `cmp`?

Nothing in `{name, age}` says whether name or age comes first. Equality
needs no order, since fields are matched by name, and text uses name order
only because it needs some fixed order. An ordering of records would turn
that arbitrary choice into a meaning: it would sort people by age because
`age` precedes `name`.

So the program states the order. A declared type writes the `cmp` it
means. `sort_on` takes a key, and a tuple key orders by its positions:
`people.sort_on(|p| (p.surname, p.name))`. The cost is a line or a wrapper
wherever records must be ordered.

### Why are fields kept in name order, and not the order first seen?

The compiler once kept fields in the order it first met each name. A
library body that named `y` before a program named `x` then printed
`{y: Nat, x: Nat}` and laid n-body's `Vec3` out as `(y, x, z)`. Name order
depends on the type alone.

### Why can the rest not be named?

Naming the rest, `{x, *r}`, would only let a signature say that two records
share the same unnamed fields. That restricts callers and gives the
function nothing: it still cannot read those fields. Update needs no name
either: `{x: e, *r}` takes the rest from the value `r`, not from a type
variable. The cost is that a definition returning the records it was passed
writes its result as `_`.

### Why may `*` be written only where a value comes in?

`*` stands for what the caller chooses, which the definition never learns.
Where a value comes in from the caller, the definition takes whatever more
the caller's value has and leaves it alone. Where the definition gives a
value out, it would have to supply fields or tags that only the caller
knows, and `Nat -> {x: Nat, *}` would read as if the definition may give
out more than it names. A declared type's values are built in one place and
taken apart in another, so its fields go both ways and hold no `*`.

The rule applies to what an alias stands for, not only to what a signature
spells out, and to a signature with `_`, where each `*` is still a rest the
caller chooses. The recourse for returning what was passed is a result of
`_`.

### Why may an update name a path?

State threaded through a walk is a record of records: a CPU's registers in
the CPU, an assembler in its cursor. Without paths, changing one nested
field names every record on the path twice, once to build it and once to
keep its rest: `{asm: {macros, *cursor.asm}, *cursor}`. With a path, the
update names only what changes: `{asm.macros: macros, *cursor}`.

The path is the read `cursor.asm.macros` with the base moved to the `*`.
Lenses, as Haskell has them, do this and more by composing getters and
setters as values. They are a library and a vocabulary, where a path is one
rule in the update a reader already knows. The cost is `.` in a key, which
no other record form has.

Patterns have no paths because a pattern already nests, and `{a.b: n, *}`
would be a second spelling of `{a: {b: n, *}, *}`.

### Why does a builder name its function?

The function is what a builder means: `Result.map2` returns the first
`Err`, `List.map2` zips, and a type may offer more than one way to
combine. Naming the function where the record is built lets a type offer
several, lets each library choose its own name, as `Match.sequence` does,
and lets a reader see what builds the record. Nothing is reserved: a
builder is calls, and any function those calls fit builds, as any type
with `add` takes `+`.

`.{` marks the builder where it is written. A builder was once a call of
one record to a function whose written signature had the shape `(F(a, e),
F(b, e), (a, b) -> c) -> F(c, e)`. That rule read the signature as it was
spelled, so a signature written through an alias, or one whose type varied
in a parameter other than its first, built nothing, a function without a
signature never built, and a call that left out two arguments was reported
as a builder. A reader could tell a builder from a call only by knowing the
signature. The mark costs one token.

The mark is a `.` before the record, as a member's and a method block's
are, rather than an operator of its own. From 12-19 to 12-20 it was `f <-
{…}`, and `<-` was one token, so `a<-1` was not `a < -1` and the meaning of
two characters turned on the space between them. A `.` followed by `{`
reads only one way, whatever the space.

### Why is a builder's record written in place, and combined in order?

Combining is not always commutative. A parser reads its fields in turn, a
log keeps its entries in order, and a command line lists its options in its
help. The order written is the order the reader sees.

A record's type has no order, so a record held by a name can be combined
only in some order of its own, such as the order of the names. Builders
once took any record and combined it in name order, so the order written
chose nothing: a log built from `open`, `write` and `close` read `close`,
`open`, `write`. A record written in place keeps the order written. The
cost is that a builder cannot take a record built elsewhere: its fields
are written out where it is built, and reordering them may change what it
returns, as reordering a block's lines may.

### Why may a builder's field be named `_`?

A builder for a parser or a log combines steps whose values nothing reads:
a separator, a keyword, a line logged before the work. Naming each would
put a field in the record that every reader of it must skip, and attaching
each to a neighbouring field with a combinator such as `then` hides it in
that field's value. `_` keeps one line for each step, in the order the
steps run. The cost is a field name with a meaning only in a builder,
rejected in any other record and in a pattern.

### Why not let a declared type pass where a record is written?

`Point : {x: Nat, y: Nat}` declares a wrapper. A value of it is a `Point`,
not a record, and an expected type checks an identity and converts
nothing. Accepting a `Point` where `{x: Nat, *}` is written would use the
expected type to remove a constructor, a conversion the language has
nowhere else.

### Why does an unsigned field read mean a record?

An unsigned field read was once a bound that a record or a declared type
with the field met, so `x_of(v) -> v.x` took both. No signature could
write that type, so the most general type of such a definition was one a
reader could not state, and the bound was judged by the module that wrote
the read, to keep a sealed type's fields private. A function generic over
"a record, or a type with a field `x`" is also a smell: a declared type is
declared to be told apart from the records of its shape, and a helper that
takes both erases the difference. Programs used it only for helpers whose
callers passed one type.

So the read means a record unless the type is known, and every inferred
type is one a signature can write. Elm, PureScript and Gleam do the same:
Elm's and PureScript's `.x` is a read of an extensible record, and
Gleam's is a read of a known custom type, and none has a bound met by
both. Roc's open record annotations, which let any record with more
fields pass, were considered, and Faun's `*` already writes them. The
cost is a
signature on a helper that reads a declared type's fields, `x_of : Point
-> _`, or the read moved to where the type is known.

### Why does a type's block read its own fields?

A getter, `count(c) -> c.count`, is the commonest method there is, and its
receiver is the type whose block it is in. Read as a record, it would be a
function of `{count: a, *}` that no `Counter` could call. The block already
makes its own constructors win over other declarations of the same word,
so its own fields winning over a record's is the same rule. A block's
function that reads a field the type has on a value meant to be some other
record is told so at its use, as a type error, never by a silent
conversion. The cost is that a block's helper over plain records of the
type's shape must say so in a signature.

### Why does an update of a wrapper name its constructor?

Reading names nothing; building a value names its type. `p.x` builds
nothing, so it reads through a wrapper. An update builds a value, so the
value it builds is named where it is written: `Point({x: 1, *p})`.

Faun has structural records, so braces always mean a record. An update
that kept its base's type, `{x: 1, *p}` building a `Point`, would make the
same braces build a record in one place and a declared type in another,
according to a type the reader may not see. An update that read through
the wrapper and built a plain record, as one did until 2026-12-17, took
the constructor off silently, the conversion the answer above rejects for
an expected type.

Every other way to build a `Point` writes `Point(…)`, and the update does
too. A constructor reads as a function call, so the update is the
constructor called with one record, and there is no form that calls a
constructor with braces alone. Rust's struct update, `Point { x: 1, ..p }`,
names the type in the same way. The rule needs no syntax of its own:
where a constructor's argument is an update, its rest may be the type the
constructor builds.

Before this rule, the update was written in two steps,
`Point(fields) = p` and then `Point({x: 1, *fields})`, a line for each
update of a wrapper. The cost now is an asymmetry: a read goes through a
wrapper, and an update or a pattern names it. A path does not go through
a wrapper, since its inner update has no constructor around it, and a
constructor's argument is checked specially where it is an update.

### Why do fields follow the constructor?

Reading or copying a field out of a sealed record is the record's version
of matching a sealed tag, so both follow the form the export list chose:
`T.*` opens the representation and `T` seals it
([tags](tags.md#why-not-mark-visibility-at-the-declaration)). A field that
could be read outside would let a caller depend on a representation the
module did not publish, and an update would let it copy every field into a
record of its own.

Per-field markers such as `pub` were considered and rejected. They would
add a third place to decide visibility, beside the export list and the
declaration, for a case that is uncommon: a sealed type that wants one
field read is given a getter. The cost is writing that getter. A third
export form, `T.fields`, publishing the fields but not the constructor,
could be added later if getters pile up.

## History

- **2026-11-18:** fields and tags are kept in name order, not the order
  first seen.
- **2026-12-14:** an update whose copied value is a lambda's parameter came
  to wait for the call the lambda is passed to, as a method call does. So
  `xs.fold(box, |box, x| Box({n: box.n + x, *box}))` copied the record
  inside the wrapper `Box`, as an update of a name of known type did.
- **2026-12-16:** a declared type's fields follow its constructor. Before,
  any module could read a sealed type's fields and copy them with an
  update.
- **2026-12-16:** a field read stopped falling back to a method of one
  parameter, so `r.name` reads only a field.
- **2026-12-17:** `T : [T({x: Nat})]` came to read its fields through,
  as `T : {x: Nat}` does, since the two are one declaration.
- **2026-12-17:** a builder came to take any record of the shape, not only
  a literal written in its call, and to pair its fields in name order, not
  the order written.
- **2026-12-17:** an update stopped copying a wrapper's record, which it had
  read through the wrapper, so the update of 12-14 became an error. An
  update copies only a record, and a wrapper's record is taken out with a
  pattern and wrapped again.
- **2026-12-17:** an unsigned field read on a value of unknown type came to
  mean a record, except inside a type's block, where it means the type's
  own field. Before, it was a bound that a record or a declared type with
  the field met, judged by the module that wrote the read.
- **2026-12-18:** an update written as the sole argument of a wrapper's
  constructor came to copy a value of that wrapper, so `Point({x: 1, *p})`
  replaced `Point(fields) = p` followed by `Point({x: 1, *fields})`.
- **2026-12-19:** a builder came to be written `f <- {…}`, which resolution
  expands into calls of `f`, combining the fields in the order written.
  Before, a call of one record to a function whose written signature had
  the shape of a pairing was a builder, of any record, combined in name
  order.
- **2026-12-19:** a builder's record came to take fields named `_`, which
  are combined and left out.
- **2026-12-19:** a record's `*` came to be rejected wherever the
  definition gives a value out, as a tag row's was. Before, `Nat -> {x:
  Nat, *}` was accepted and failed only where the body returned a record,
  and a callback's parameter could write one. In a signature with `_`, each
  `*` became a rest of its own, which the body can neither fill nor join
  with another.
- **2026-12-20:** a builder came to be written `f.{…}`, so that `a<-1`
  reads as `a < -1`.

## Related

- [Tags](tags.md): variant rows, the other kind of row, whose `*` means
  what a record's does
- [Tuples](tuples.md): positional products, which do have `cmp`
- [Types](../types.md): row polymorphism and inference
- [Methods](../forms/methods.md): declared types over records, and asking
  for derived members
- [Effects](../forms/effects.md): each field of a record that contains a
  file is consumed separately
