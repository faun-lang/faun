# Types

## Inference

Every type is inferred (Hindley–Milner with rows), so a signature is
optional. A definition gets its most general type. A method it calls on a
value of unknown type becomes a `where` bound:

```ruby ignore
double : a -> a where a.add : (a, a) -> a
double(x) -> x + x
```

Several bounds are joined by `&`: `where a.zero : a & a.add : (a, a) -> a`.
Commas would not say where the list ends, since a bound and the next
definition can both begin with a name.

- **A signature is checked,** and the body may use only what it states.
- **`_` leaves a part to inference,** most often a result's error row:
  `parse : Str -> _`. Such a signature takes no `where`.
- **An unsigned function is generic, an unsigned value is not.** `n = 200`
  has one type, which its uses across the program decide. A signature can
  make a value generic: `none : List(a)`.
- **A bound is structural.** Any type with the member meets it, and nothing
  declares that it does. In the body, `a.zero` reads a member of the type
  `a`, even where the module defines a value `a`. A member can take a
  function but, like any definition, returns none.

Everything is specialized: a definition is compiled once for each set of
types, and a bound becomes a direct call.

## Names for types

- **`Point = {x: Nat, y: Nat}` is an alias,** the same type under another
  name. `Equatable(a) = where …` names a set of bounds.
- **`Email : Str` declares a type of its own** ([data](data.md)).

## Rows

A record's fields and a tag's cases form a row, which may be open: `{name:
Str, *}` is any record with a `name`, and the failures of two `?`s join into
one row. `*` is the part only the caller knows, so it may be written only
where a value comes in from the caller: in a parameter, or in the result of a
callback or of a bound's member.

**A value returned may have fewer tags than the signature's result.** Each
value a signed definition returns is checked against the signature on its
own: a clause's, a guard's, a `return`'s, a `?`'s error, and each branch of
an `if` and arm of an `is` that is the result.

```ruby
or_empty : (Result(Nat, [Missing]), Bool) -> Result(Nat, [Missing, Empty])
or_empty(found, any) -> if any then found else Error(Empty)
```

In `r = if …` and in an unsigned definition, the branches join into one row
instead. A parameter that its signature says is an `[A]` cannot join a wider
one there.

## `[]` never returns

`[]`, the row with no tags, has no values. It is the result of `exit!`. Where
paths join, a path of type `[]` takes the type of the others, so `if ok then
3 else host.exit!(2)` is a `Nat`. It works one way: no value becomes `[]`.

## When nothing decides a type

- **A numeral** is a `Nat`, or an `Int` if it is negated. If a method called
  on it belongs to only one integer type, it is of that type: the `97` in
  `97.is_ascii_letter()` is a `U8`. One with a point or an exponent is an
  `F64`.
- **A type only shown or compared** is `[]`, as the element of a printed
  `[]`. No value has that type, so the choice changes nothing.
- **A type that no value has,** as the element of the `[]` in `[].size()`, is
  never asked for, since it cannot be seen.
- **Anything else** is an error that asks for a type.

## Why?

- **Why bounds, and not traits?** Nothing to declare, implement or import,
  and one `add` for each type, so no instances can conflict. Bounds can be
  inferred. The cost is that a bound states a shape and no law.
- **Why no subtyping?** Inferred types stop being readable. Rows cover most
  uses. The cost is that only a returned value's row widens.
- **Why no higher-kinded or higher-rank types?** Inference stops being
  decidable, and here they would share only a name. The cost is that
  `traverse` is written once for each container.
- **Why may a recursion not grow its type?** Each type is a copy, so `nest(x,
  n) -> 1 + nest([x], n - 1)` needs endless copies. Use a regular type, such
  as de Bruijn indices in a syntax tree.
- **Why is an error sometimes far from the mistake?** Inference joins a whole
  definition's uses. Writing the signature moves the error to the
  definition.

## Why no dependent types?

In ordinary software a proof is a second program to write, read and change
with every requirement. Even with the proof written by a machine, people
read and review the type that states it. The checker would also have to run
the program, which may not terminate.

What covers the same ground with nothing written: matches that must be
exhaustive, operations defined for every input, constructors private to the
module that checks them, resources consumed exactly once, and rows that list
every failure.

Refinement types need no proofs, but keep the predicates in signatures and
add a solver whose failures a reader cannot argue with.

**Sizes in types are still open.** A size compared only for equality is one
more kind of type variable, inferred and erased with no solver. It is worth
adding if real programs lose `Result`s from lookups, and if a program that
writes no sizes reads and checks as it does today.
