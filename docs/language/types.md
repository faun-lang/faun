# Types

This note owns how Faun gives every value a type: inference, signatures and
`_`, `where` bounds, aliases, defaulting, and specialization. Rows are summarized here
and owned by [records](values/records.md) and [tags](values/tags.md).
Numerals are owned by [numbers](values/numbers.md).

## Inference

Faun infers types by Hindley–Milner (HM): each definition gets its most
general type by unification, with no annotation needed. Polymorphism is
rank-1: a type variable is chosen once per use, and quantifiers are only
at the outside of a type. An unsigned definition is generic, and each
member it uses of a value becomes a `where` bound on that value's type. So
`double(x) -> x.mul(2)` accepts every type with a `mul`, and a use whose
type lacks the member is rejected at the use.

Every inferred type can be written as a signature, with `_` for a result
whose row a caller may extend. A field read is no bound: it reads a record
where the value's type is not known ([records](values/records.md)).

Records and tag unions are row-polymorphic: a row is a set of fields or
tags that may be open (a caller's value can have more) or closed. Rows are
unified like any other type, so `{name: Str, *}` accepts any record with a
`name`, and the failure tags of two `?`s join into one row.

## Signatures

A signature is optional. Where one is written, the body is checked against
it and may use only what it states: a body that calls a member of a type
variable is rejected until the signature's `where` has that member. In the
body, `a.zero` reads the member of type variable `a`, so no parameter or
local may be named as one of the signature's type variables.

A function is generic, and a value is not. A top-level definition with
no parameters is a constant, built once
([computation](computation.md#a-constant-is-evaluated-once)), so like a
local it has one type at every use. Its uses across the program decide
that type, and a numeral that no use decides takes its default. So with
`byte : U8 -> U8`, `n = 200` used as `byte(n)` is a `U8` everywhere: `n +
n` is 144, and a use of `n` as a `Nat` is rejected. A signature on the
value states its type outright.

A signature may write `_` for any part of a type it leaves to the clauses.
The definition is then inferred as an unsigned one is, starting from what
is written, so it takes no `where` bounds. `_` is a type only in a
function's signature. A data declaration or an alias states its type in
full.

## Bounds

A `where` bound requires a member of a type variable's type, by its shape,
as `a.add : (a, a) -> a` does. It is structural: any type that has the
member meets it, and nothing declares that it does. An unsigned definition
infers its bounds. A signed one writes them, joined by `&`:
`sum : List(a) -> a where a.zero : a & a.add : (a, a) -> a`.

A bound may name a variable the signature does not, when an implementation
determines it, such as the type a `fold` passes its callback. A bound on a
variable that no parameter or result names is rejected, and so is one whose
types no implementation fixes at its use.

## Aliases

`Name(a) = type` names a type. It is transparent: it expands where it is
used, and nothing downstream sees the name. An alias must use every
parameter and may not name itself, directly or through another.

`Name(a) = where …` names a set of bounds, applied in a `where` clause and
nowhere else. The standard library names the bounds that the derived
members meet, such as `Equatable(a)` and `Hashable(a)`.

A type with an identity of its own is declared with `:`
([tags](values/tags.md)).

## What never returns

`[]`, the tag row with no tags, has no values, so it is the type of what
never returns: `exit!` and `main!` return it
([effects](forms/effects.md)). Where paths join, a path whose type is `[]`
takes the type of the others, and where every path is `[]`, so is the join.
The joins are the branches of an `if`, the arms of an `is`, and a `return`
or leaving line with the result of its clause or lambda.

The rule is one-way: no value becomes `[]` by it. `bad : Nat -> []`
returning `3` is rejected, and an `if` whose branches both exit is a `[]`
and cannot be used as a number. Only a path known to be `[]` when its
definition is checked fits: in an unsigned helper whose `host` is still
generic, `host.exit!(2)` is not yet `[]`, so a signature naming `Host` is
needed. A branch that never returns ends the program, so it must consume
its resources: an open `File` there is rejected
([effects](forms/effects.md#resources)).

## Defaulting

A type that nothing decides, in a definition or in its uses, takes a
default where the program needs one, and is an error where it has none.

- **A numeral** defaults to `Nat`, or to `Int` when it is negated
  ([numbers](values/numbers.md)).
- **Any other type whose values are only shown or compared for equality**
  defaults to `[]`, the row with no tags. So `[].inspect()` is `"[]"`, `[]
  == []` is `True`, and a stub's `Ok("")`, whose error type nothing
  decides, is printed as a `Result(Str, [])`. No value has the type `[]`, so the default never changes what a
  program does.
- **A type that needs any other member** takes no default. Sorting an
  empty list, `[].sort()`, needs its element type's `cmp`, and is rejected
  with help to write the type.

## Specialization

Faun compiles a whole program at once and monomorphizes it: each generic
definition is compiled once for each set of concrete types it is used at,
and each bound becomes a direct call of that type's own member. No type
variable or bound exists at run time. Functions passed to a call are
specialized the same way ([functions](values/functions.md)).

Polymorphic recursion, where a definition calls itself at another type, is
never inferred, so an unsigned definition that needs it is rejected. With a
signature it is checked, and accepted where the types it reaches are
finite. A call that grows the type in each recursive call, as
`nest(x, n) -> 1 + nest([x], n - 1)` does, is rejected, since it would need
a definition for every call. A type that contains itself at a larger type,
`Nest(a) : [Flat(a), Deeper(Nest((a, a)))]`, is rejected at its declaration
for the same reason.

## Rationale

### Why Hindley–Milner with rows?

HM gives every definition a principal type: one most general type, found
without annotations, of which every other valid type is an instance. That
is why signatures can be optional. Rows add structural records and tags
without leaving HM: an open row is one more variable to unify, so a
function can require "a record with a `name`" and failure tags can join
across `?` without a declared error type.

The cost is that inference is not local: a type error can be reported at a
use and not in the definition that is wrong. Writing the signature moves
the error back to the definition.

### Why are signatures optional, and why `_`?

A signature should be written for a reader, not for the compiler. The
n-body benchmark is written twice:
[faun-lang/benchmarks' n-body](https://github.com/faun-lang/benchmarks/tree/main/suites/benchmarks-game/n-body)
with signatures, and `examples/nbody-untyped` with none, each type
inferred.

Most signatures restate what inference finds. Some choose: `s : U8` above
is part of the program, and deleting it changes the result. That happens
only where nothing else decides the type, as with Haskell's defaulting.

`_` covers the common middle case. A function's parameters and result are
worth writing. Its failure row is the union of what its `?`s pass on, and
writing it by hand means editing the signature every time a callee gains a
failure.

### Why does a type only shown or compared default to `[]`?

A stub's `Ok("")` leaves its error type open, and printing the `Result`
needs that type's `inspect`; printing an empty list needs its element's.
Rejecting these would ask for a signature that says nothing a reader needs.
GHCi's extended defaulting chooses `()` for the same reason. `[]` is
Faun's choice because it has no values: nothing can build one, so whatever
`inspect` or `equals` it has is never called on a value, and the choice
cannot change what the program does. A member that would be called on
values of the type, such as `cmp` to sort, could, so it gets no default.

### Why structural `where` bounds instead of traits or typeclasses?

A type meets a bound by having the member, as a Go interface is met. There
is no trait to declare, no `impl` to write, and no instance to import, so
there is no orphan rule and no overlap: a type has one `add`, and every
bound that requires `add` gets it. Bounds can be inferred, because the
member a body calls is the bound.

The cost is that a bound says nothing about meaning. Any type with a
`zero : a` and an `add : (a, a) -> a` meets the bounds of a sum, whether
or not its `add` is associative. Constraint aliases name a set of bounds, as
`Hasher(h)` does, without a declaration that a type must opt into.

### Why are bounds joined by `&`?

A `where` list has no closing bracket: it ends where the signature does.
With commas, a comma after the last bound would leave the parser unable to
tell a further bound from the next definition, as both can begin with a
name, so the last bound could take none, the one comma list with that
rule. No type contains `&`, so a bound after an `&` is the only reading,
and the list ends at the first bound with none after it. It reads as "where
this and that", as Java's `T extends A & B` and Swift's `A & B` do.

The cost is that `&` cannot become an operator on types. A `where` before
each bound was the other choice; it repeats a long keyword where most of
these lists are written one bound to a line.

### Why no runtime dictionaries?

Haskell passes a typeclass's methods to a generic function as a record at
run time, a dictionary. Faun's functions are second-class: they cannot be
stored in data ([functions](values/functions.md)), and a dictionary is a
record of functions. Monomorphization removes the need: every bound is
known at each specialization, so each call is a direct call, which the
optimizer can then inline.

The cost is code size, one copy per instantiation, and no separate
compilation of generic code. Faun already compiles whole programs from
source.

### Why are aliases transparent?

An alias names a long type, such as a record of options or a row of
failures. It does not create one. Structural values are built anywhere,
from literals, so an alias with its own identity would reject the records
it names. Where identity is needed, `:` declares a type, and its
constructor can be kept private with `export {T}`.

Because an alias is the type it names, `Tagged(unit) = Nat` cannot
distinguish `Tagged(Meters)` from `Tagged(Feet)`. It is rejected, so it
cannot promise a distinction it does not keep.

### Why no subtyping?

HM with subtyping can infer (Dolan's MLsub), but it infers a type plus a
set of constraints that needs simplifying heuristics to read, so a user can
no longer predict the inferred type. Variance would also affect layout,
method resolution and specialization.

Rows cover most uses of subtyping: a function requires `{name: Str, *}` and
accepts any record with a `name`, and tag rows widen by joining. The cost
is no heterogeneous collections and no implicit widening of a declared
type: a conversion is written. The one exception is `[]`, the type of what
never returns, in the next answer.

### Why does a path that never returns fit any join?

A program that cannot continue exits, in a branch or an arm beside the
paths that do continue. Unifying the paths of a join requires their types
to be equal, and `[]` equals only itself. So a helper that reads an
argument or exits, and returns a `Nat`, could not be written.

The rule is one-way, so no value is passed out as a `[]`, and no value of
another type is passed where a `[]` is expected. It applies only at joins,
the branch, arm, `return` or whole body where a call that never returns
ends a path. As an argument or an operand such a call is a `[]` like any
other value, and fits only a parameter whose type is a variable or `[]`.

The cost is one rule in the checker, applied where it already unifies
paths, at 2–4% of checking time.

### Why not make `[]` a free type variable or a coercion?

- **`[]` equal to every type.** Unification is symmetric, so values would
  flow into `[]` as freely as out of it: `bad` above would check, and its
  `3` could be read as a `Str`. Unsound.
- **A free result, `exit! : (Host, U8) => a`,** as OCaml's `exit`. HM needs
  no new rule, but the signature stops saying the call never returns, and
  every helper that exits would need the same idiom.
- **A coercion wherever a type is expected,** as Rust's `!`. More general,
  and a form of subtyping in inference. It would add nothing in a language
  whose effects are written on lines of their own.
- **An explicit `absurd : [] -> a`,** as Haskell's. No rule, but
  `host.exit!(2).absurd()` in exactly the code the rule simplifies.

### Why no higher-kinded or higher-rank types?

Unifying `f(a)` with `List(Nat)` has more than one solution, and
higher-order unification is undecidable in general (Goldfarb 1981).
Higher-rank types, where a function's parameter is itself generic, need an
annotation at every such binder to stay decidable.

The abstraction would also gain little here. Under monomorphization a
`Functor` over `List` and over a tree compiles to per-type code, so it
shares only a name. Structural resolution already finds `xs.map(f)` on a
`List`. The library has little to share: `map` is defined on `List` only,
and the `fold`s take callbacks of different shapes, `(b, a) -> b` for a
list and `(a, k, v) -> a` for a map.

The cost: code generic over any container, such as `traverse`, is written
once per container, and there is no monad abstraction or `do`-notation.

### Why is polymorphic recursion limited?

Inferring it is undecidable (Henglein 1993), so an unsigned definition
never has it. A signature makes it checkable, and Faun accepts it.
Specialization adds the second limit: each instantiation is a separate
definition, so a definition must reach finitely many. `nest` above would
need one for `a`, `List(a)`, `List(List(a))` and so on without end.

The cost is non-regular datatypes, such as a syntax tree whose variables
are typed by the binders around them, `Lam(Term(Maybe(a)))`. The recourse
is a regular encoding: de Bruijn indices, `Var(Nat)`, give the same tree
with scope checked by the program and not by the type.

## History

- **2026-11-04:** a path whose type is `[]` fits any join. Before,
  `if ok then 3 else host.exit!(2)` was rejected.
- **2026-12-17:** a parameter or local named as a type variable of its
  definition's signature became an error. Before, the local hid the type
  variable, so `a.zero` read a field of the local.
- **2026-12-17:** a top-level value became monomorphic, like a local, with
  its type fixed by its uses across the program. Before, its numerals
  stayed generic, so `t = 200` was a `U8` at one use and a `Nat` at
  another.
- **2026-12-17:** a method call whose receiver nothing decides stopped
  taking the method of the one type in scope that has it. In an unsigned
  definition it is a bound; elsewhere it is an error.
- **2026-12-17:** defaulting to `[]` became a rule here. It had been
  stated only as a reason in the rationale.
- **2026-12-17:** a field read stopped being a bound, so every inferred
  type became one a signature can write.
- **2026-12-20:** bounds came to be joined by `&`. Before, they were parted
  by commas, and the last could take none.

## Related

- [Records](values/records.md): record rows, update and builders
- [Tags](values/tags.md): tag rows, how they join and close
- [Numbers](values/numbers.md): how a numeral takes its type
- [Functions](values/functions.md): callbacks, specialized like bounds
- [Effects](forms/effects.md): `exit!`, and what a path that never returns
  must consume
- [Methods](forms/methods.md): type blocks, and members a type derives
- [Dependent types](dependent-types.md): why types stop here
