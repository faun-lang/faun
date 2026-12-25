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
Commas would not show where the list ends, since a bound and the next
definition can both begin with a name.

- A signature is checked, and the body may use only what it states.
- `_` leaves a part to inference, most often a result's error row:
  `parse : Str -> _`. Such a signature takes no `where`.
- A function without a signature is generic. A value without one is not:
  `n = 200` has one type, which its uses across the program decide. A signature
  can make a value generic: `none : List(a)`.
- A type meets a bound if it has the member, and does not have to declare that it
  does. In the body, `a.zero` reads a member of the type `a`, even where the
  module defines a value `a`. A member can take a function but, like any
  definition, cannot return one.

A definition is compiled once for each set of types it is used with, so a call
through a bound becomes a direct call.

## Names for types

- `Point = {x: Nat, y: Nat}` is an alias, the same type under another
  name. `Equatable(a) = where …` names a set of bounds.
- `Email : Str` declares a type of its own ([data](data.md)).

## Rows

A record's fields and a tag's cases form a row, which may be open: `{name:
Str, *}` is any record with a `name`, and the failures of two `?`s join into
one row. `*` stands for the part that only the caller knows, so it may be written
only where a value comes in from the caller: in a parameter, or in the result of
a callback or of a bound's member.

A value that a definition returns may have fewer tags than the signature's
result. Each value a signed definition returns is checked against the signature
on its own: a clause's, a guard's, a `return`'s, a `?`'s error, and each branch
of an `if` and arm of an `is` that is the result.

```ruby
or_empty : (Result(Nat, [Missing]), Bool) -> Result(Nat, [Missing, Empty])
or_empty(found, any) -> if any then found else Error(Empty)
```

In `r = if …` and in an unsigned definition, the branches join into one row
instead. A parameter that its signature says is an `[A]` cannot join a wider
one there.

## `[]` never returns

`[]` is the row with no tags, so no value has that type. It is the result of
`exit!`. Where paths join, a path of type `[]` takes the type of the others, so
`if ok then 3 else host.exit!(2)` is a `Nat`. A value of another type never
becomes `[]`.

## When nothing decides a type

- A numeral is a `Nat`, or an `Int` if it is negated. If a method called
  on it belongs to only one integer type, it is of that type: the `97` in
  `97.is_ascii_letter()` is a `U8`. One with a point or an exponent is an
  `F64`.
- A type whose values are only shown or compared is `[]`, such as the element
  of a printed `[]`. No value has that type, so the choice changes nothing.
- The compiler does not ask for a type that no value has and that cannot be seen,
  such as the element of the `[]` in `[].size()`.
- Anything else is an error that asks for a type.

## Why?

- **Why bounds, and not traits?** A bound needs no declaration, implementation
  or import. Each type has one `add`, so two instances cannot conflict. Bounds
  can also be inferred. The cost is that a bound gives the type of a member and
  cannot state a law, such as that `add` works in either order.
- **Why no subtyping?** Inferred types stop being readable. Rows cover most
  uses. The cost is that only a returned value's row widens.
- **Why no higher-kinded or higher-rank types?** Inference stops being
  decidable, and the functions they would unite share only a name. The cost is
  that `traverse` is written once for each container.
- **Why may a recursion not grow its type?** The compiler makes a copy of
  a definition for each type, so `nest(x, n) -> 1 + nest([x], n - 1)` needs
  endless copies. Use a regular type, such as de Bruijn indices in a syntax tree.
- **Why is an error sometimes far from the mistake?** Inference joins a whole
  definition's uses. Writing the signature moves the error to the
  definition.

## Why no dependent types?

In ordinary software a proof is a second program to write, read and change
with every requirement. Even if a machine writes the proof, people have to read
and review the type that states it. The checker would also have to run
the program, which may not terminate.

Faun prevents many of the same mistakes without proofs. Matches must be
exhaustive, operations are defined for every input, and a constructor can be
private to the module that checks its values. Resources are consumed exactly
once, and rows list every failure.

Refinement types need no proofs, but they put the tests in signatures and
need a solver. When the solver fails, a reader cannot tell it why the
test holds.

Sizes in types are still an open question. If sizes are only compared for
equality, a size is one more kind of type variable, inferred and erased with no
solver. They are worth adding if real programs could then drop `Result`s from
lookups, and if a program that writes no sizes reads and checks as it does today.
