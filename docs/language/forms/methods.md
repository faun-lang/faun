# Methods

This note owns a type's own functions: the `.( )` block of a type
declaration, the methods and values in it, how a dot call finds them, the
members the compiler derives (`equals`, `cmp`, `inspect` and `hash_into`),
and which of a type's parts other modules see. Operators are methods by
another spelling, owned by [operators](operators.md). Export lists are owned
by [modules](modules.md).

## Type blocks

A type declaration may end in a block, `.(` … `)`, of signatures, clauses
and values, as the top level has.

- **Outside the block** a method is called with a dot on a value,
  `v.add(w)`, or qualified by its type, `Vec2.add(v, w)`. A value of the
  block is named by its type, `Vec2.zero`. A bare `add(v, w)` is an unknown
  name.
- **Inside the block** a sibling is called by its bare name. A bare name
  that is both a sibling and a top-level or imported definition is an error,
  whose help writes the sibling as `T.helper(…)`, so adding an import never
  changes what a method calls.
- **Inside the block, the type's own names are its own.** A bare word the
  type declares is its constructor, in its examples too
  ([tags](../values/tags.md)), and a
  field read of a value whose type is not yet known is the type's field
  where the type has one ([records](../values/records.md)). So the getter
  `count(c) -> c.count` takes a `Counter` without a signature. Outside a
  block, such a read is a record's.
- **`receiver.method(arguments)` calls the method with the receiver first.**
  The method is chosen while type-checking, by the receiver's type. There is
  no runtime dispatch. Where the receiver's type is not yet decided, the call
  is a `where` bound of an unsigned definition, and where nothing ever
  decides it, an error. A field read is never a bound: it reads a record
  where the type is not known. No method is chosen because it is
  the only one in scope. A numeral's type is one of the numeral types
  ([numbers](../values/numbers.md)), so its methods are theirs alone.
- **The spelling decides between a field and a method.** `p.count` reads
  the field, `p.count()` calls the method, and `Counter.count` names the
  method as a value. There are no bound methods and no partial
  application, so a dot on a value never makes a function.
- **A field and a method may share a name.** Each is reached by its own
  spelling, so the getter `count(c) -> c.count` reads the field and does
  not call itself. Where the field is hidden, `p.count` is an error whose
  help calls the method.
- **A method of a value's type can be called** whether or not the caller
  imported the type.
- **A type has one block, in its declaration.** No other module, and no
  second block, can add a method.
- **A sum forwards a method to what it contains** by one clause for each
  constructor. A constructor can be passed, so a helper can wrap the new
  value again.

## Derived members

A type's block requests `equals`, `cmp`, `inspect` or `hash_into` by writing
its signature with no clauses, and the compiler derives the member from
what the type contains.

- **A sum's values** are equal where they are one constructor with equal
  fields. They are ordered by which constructor the type declares first,
  then by their fields in turn, and written as a tag is.
- **A wrapper is a sum of one constructor.** `Email : Str` is
  `Email : [Email(Str)]`, so its members are that sum's: it is written
  `Email("a@b.c")`, and it is equal and ordered as its field is. A record
  has no order, so neither has a wrapper of one.
- **A field whose type is a variable** is reached through a `where` bound
  that the signature writes: `equals : (Box(a), Box(a)) -> Bool where
  a.equals : (a, a) -> Bool`.
- **Only the four shapes are derived,** each over the type itself. Any other
  signature without clauses is rejected.
- **A type with `cmp`,** written or derived, has `equals` from it: equal
  where `cmp` returns `Eq`. Declaring both is rejected.
- **Structural types need no declaration.** A closed record has `equals`,
  `inspect` and `hash_into`. A tuple has those and `cmp`, position by
  position. A closed tag row has `equals` and `inspect`. An open record, or a
  row that a caller may still add tags to, has none of them, since part of
  the value is the caller's.
- **A nominal type has none until it requests one,** and the error for a
  missing member gives the signature that derives it.

## Visibility

Exporting a type exports its methods; its constructors stay private unless
it is exported as `T.*` ([modules](modules.md)). A record wrapper's fields
follow its constructors, so outside the module a sealed type's fields are
reached through its methods: a getter named like the field,
`count(c) -> c.count`, called as `p.count()`, and a `with_count` that
returns a copy with one field changed, which takes the place of
`{count: n, *p}`
([style](../../development/STYLE.md#getters-and-setters)). A derived `inspect` writes every
field, so a sealed type that derives it publishes its fields as text.

A method has no visibility of its own: whoever has a value can call every
method of its type, even where the type itself is not exported. A helper
that should stay private is a top-level definition that the module does
not export.

## Rationale

### Why are methods written in a block on the type?

So that a dot call has one place to look. `x.len()` means the `len` in the
block of `x`'s type, decided by the type alone, with no import, no trait in
scope and no search through instances. The block also keeps each type's
operations in one place, and lets two types each have a `len` without their
names clashing at the top level.

Generic code does not need a trait to ask for a method: a `where` bound
names the member and is met by any type whose block has it
([types](../types.md)).

### Why can no other module add a method to a type?

A method added from elsewhere would make what `x.m()` means depend on which
modules are loaded. Rust's orphan rule exists for that problem across
separately compiled crates; Faun compiles the whole program at once, so the
rule is not forced by the compiler, but keeping a type's methods in its
declaration keeps every member, derived or written, readable in one place.
The cost is the half of the expression problem this leaves open: adding an
operation to a type you do not own means a top-level function, called as
`triple(n)` rather than `n.triple()`, or a type of your own that wraps it.

### Why does a dot without parentheses never call a method?

So that a dot reads one way. When `p.count` could also call a method of one
parameter, a field and a method of the same name made it ambiguous, and
the rule that settled it, the method wins, made the natural getter
`count(c) -> c.count` call itself forever. With the spelling deciding, a
field and a method of one name do not interact, and a reader knows what
`p.count` does without looking at the type's block. The cost is two
characters at each call of a getter.

### Why is a derived member asked for by a bodyless signature?

The signature is what a written member would start with, so the request
costs one line and adds no keyword. It says exactly what is derived and
with what bounds: `Box(a)`'s `equals` requires `a.equals` of its field, and
the signature is where that bound is written.

Ori tried inferring which bodyless method was wanted, and withdrew it
twice. Deciding by name made `to_str` and `to_string` adjacent lines of
identical shape and opposite behaviour, so renaming a method inverted it.
Deciding by shape meant that adding a nullary constructor to a working type
silently switched a method from forwarding to its payload to rendering its
constructor. In both, a declaration's meaning came from somewhere other
than what it says. Faun keeps the rule narrow: only the four names, each
with its one shape. Any other signature without clauses is rejected, so a
forgotten body is an error and not a derivation.

### Why does a nominal type not get `equals` without asking?

A type's name is a claim that its meaning may differ from its shape. A
version that ignores its build tag, or a fraction where 2/4 is 1/2, is
equal by a rule the fields do not show. A record or a tuple has no name to
make that claim, so its shape is its meaning and its members are derived
without a request. The cost is a line in each nominal type that wants the
structural member. The error for using one without it gives the line to
write.

### Why can't a sum's name stand for its constructors?

It could: `open(Bot(bot))` matched any constructor of `Bot`, and
`Bot(next)` in the body built the one that matched. It looked like a
constructor and was not one. What the body built depended on the
parameters, and the clause was checked once for each constructor, with
`bot` at a different type each time. It also worked only in a clause's
parameters, once, and where every constructor had as many fields.

The cost of leaving it out is a clause for each constructor in each method.
The arena's three methods take fifteen clauses instead of three. No other
program here used it.

### Why at most one of `equals` and `cmp`?

Two definitions of one fact can disagree. Rust allows `PartialEq` and `Ord`
to be written separately and documents that they must agree; nothing checks
it. In Faun a type with an order has its equality from that order, so
`a.cmp(b) == Eq` with `a != b` cannot be written. A `Version` whose `cmp`
reads its `major` and `minor` and not its `build` has two versions equal
where they differ only in `build`. The build tag takes part in neither the
order nor the equality, and the two cannot disagree about it.

A type may still have equality without an order. `List` has `equals` and no
`cmp`: an `equals` derived from a `cmp` requires what that `cmp` requires,
so lists of records, which have no order, could not be compared at all. The
cost is a type whose `==` should differ from its order's `Eq`. The floats are that
case: their `cmp` is the standard's total order, so `==` follows it and a
NaN equals itself, and IEEE 754's comparison is the named `numeric_equals`
([floats](../values/floats.md)).

## History

- **2026-12-06:** a sum's name stopped standing for its constructors in a
  clause's parameters.
- **2026-12-16:** a sealed type's fields became private to its module, and
  are read outside it through methods.
- **2026-12-16:** `p.count` stopped calling a method. Before, it called a
  method of one parameter where no field of that name answered, and for
  part of the day a method won over a field of its name.
- **2026-12-17:** a bare name in a block that is also a top-level or
  imported definition became an error. Before, the definition outside the
  block won.
- **2026-12-17:** a method call on a receiver whose type nothing decides
  stopped choosing the one type in scope with that method. It is a bound of
  an unsigned definition, and an error elsewhere.
- **2026-12-17:** a wrapper's derived `to_str` came to write its
  constructor, `Email("a@b.c")`, as the sum it is short for does, where it
  had written only what it wraps.
- **2026-12-17:** inside a type's block, a field read of a value whose type
  is not known came to read the type's own field, as a bare word there is
  its own constructor. Outside a block, such a read means a record.
- **2026-12-18:** the derived member that writes a value as source was
  renamed from `to_str` to `inspect`, since a `t.to_t()` returns its
  receiver unchanged and `Str.to_str` quoted it. Roc and Gleam name it
  `inspect`. A type that declares `to_str` without clauses is told to
  rename it.

## Related

- [Operators](operators.md): `==`, `<` and the rest as calls of these
  members
- [Modules](modules.md): export lists, and `T` against `T.*`
- [Types](../types.md): `where` bounds, which generic code uses instead of
  traits
- [Tags](../values/tags.md): constructors, `Type.Ctor`, and structural rows
- [Records](../values/records.md) and [tuples](../values/tuples.md): the
  members they have without declaring them
- [Functions](../values/functions.md): definitions, values and callbacks
