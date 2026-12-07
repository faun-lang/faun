# Methods

This note owns a type's own functions: the `.( )` block of a type
declaration, the methods and values in it, how a dot call finds them, the
members the compiler derives (`equals`, `cmp`, `to_str` and `hash_into`),
and which of a type's parts other modules see. Operators are methods by
another spelling, owned by [operators](operators.md). Export lists are owned
by [modules](modules.md).

## Type blocks

A type declaration may end in a block, `.(` … `)`, of signatures, clauses
and values, as the top level has:

```ruby
Vec2 : {x: Int, y: Int}.(
  zero = Vec2({x: 0, y: 0})

  add : (Vec2, Vec2) -> Vec2
  add(Vec2({x: a, y: b}), Vec2({x: c, y: d})) -> Vec2({x: a + c, y: b + d})

  twice(v) -> add(v, v)

  equals : (Vec2, Vec2) -> Bool
)

v : Vec2
v = Vec2({x: 1, y: 2})

expect v.add(v) == v.twice()
expect Vec2.add(v, Vec2.zero) == v
```

Outside the block a method is called with a dot on a value, `v.add(w)`, or
qualified by its type, `Vec2.add(v, w)`. A value of the block is named by
its type, `Vec2.zero`. A bare `add(v, w)` outside the block is an unknown
name. Inside it, a sibling is called by its bare name.

`receiver.method(arguments)` calls the method with the receiver first. The
method is chosen while type-checking, by the receiver's type: there is no
runtime dispatch. A method of a value's type can be called whether or not
the caller imported the type.

A type has one block, in its declaration. No other module, and no second
block, can add a method.

### Forwarding from a sum

A sum forwards a method to what it contains by one clause for each
constructor. A constructor can be passed, so a helper can wrap the new
value again, as the arena example does:

```ruby ignore
open : Bot -> (Throw, Bot)
open(Rotate(bot)) -> rewrap(bot.open(), Rotate)
open(Freq(bot)) -> rewrap(bot.open(), Freq)

rewrap : ((Throw, a), (a -> Bot)) -> (Throw, Bot)
rewrap((throw, next), wrap) -> (throw, wrap(next))
```

## Derived members

A type's block requests `equals`, `cmp`, `to_str` or `hash_into` by writing
its signature with no clauses, and the compiler derives the member from
what the type contains:

```ruby
Size : [Small, Medium, Large].(
  cmp : (Size, Size) -> Order

  to_str : Size -> Str
)

Box(a) : [Box(a)].(
  equals : (Box(a), Box(a)) -> Bool where a.equals : (a, a) -> Bool
)

expect Small < Large & Large.to_str() == "Large"
expect Box("a") != Box("b")
```

- A sum's values are equal where they are one constructor with equal
  fields. They are ordered by which constructor the type declares first,
  then by their fields in turn, and written as a tag is, `Filled(1, x)`.
- A wrapper's member is that of what it wraps: `Vec2` above is equal where
  its records are, and written as its record is, `{x: 1, y: 2}`. A record
  has no order, so neither has a wrapper of one.
- A field whose type is a variable is reached through a `where` bound that
  the signature writes, as `Box(a)` does.
- Only the four shapes are derived, each over the type itself. Any other
  signature without clauses is rejected.

A type with `cmp`, written or derived, has `equals` from it: equal where
`cmp` returns `Eq`. Declaring both is rejected.

Structural types need no declaration. A closed record has `equals`,
`to_str` and `hash_into`. A tuple has those and `cmp`, position by
position. A closed tag row has `equals` and `to_str`. An open record, or a
row that a caller may still add tags to, has none of them, since part of
the value is the caller's. A nominal type has none until it requests one,
and the error for a missing member gives the signature that derives it.

## Visibility

Exporting a type exports its methods; its constructors stay private unless
it is exported as `T.*` ([modules](modules.md)). A method has no visibility
of its own: whoever has a value can call every method of its type, even
where the type itself is not exported. A helper that should stay private is
a top-level definition that the module does not export.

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
`a.cmp(b) == Eq` with `a != b` cannot be written:

```ruby
Version : {major: Nat, minor: Nat, build: Str}.(
  cmp : (Version, Version) -> Order
  cmp(Version(a), Version(b)) -> a.major.cmp(b.major) | a.minor.cmp(b.minor)
)

v : (Nat, Nat, Str) -> Version
v(major, minor, build) -> Version({major, minor, build})

expect v(1, 2, "x") == v(1, 2, "nightly")
```

The build tag takes part in neither the order nor the equality, and the
two cannot disagree about it.

A type may still have equality without an order. `List` has `equals` and no
`cmp`: an `equals` derived from a `cmp` requires what that `cmp` requires,
so lists of records, which have no order, could not be compared at all. The
cost is
a type whose `==` should differ from its order's `Eq`. The floats are that
case: their `cmp` is the standard's total order, so `==` follows it and a
NaN equals itself, and IEEE 754's comparison is the named `numeric_equals`
([floats](../values/floats.md)).

## History

- **2026-12-06:** a sum's name stopped standing for its constructors in a
  clause's parameters.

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
