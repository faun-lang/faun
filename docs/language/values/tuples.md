# Tuples

A tuple is a product of two or more values distinguished by position, `(1,
"a")`. This note owns tuples: how they are written, built and destructured,
the members they have without declaring them, and why they stay separate
from records.

## Tuples and their types

- **A tuple and its type** are written the same way, members between
  parentheses: `(1, "a")` is a `(Nat, Str)`.
- **A tuple has two members or more.** One expression in parentheses is
  that expression grouped, and `(1,)` is rejected. There is no unit tuple:
  the unit value is the empty record `{}`.
- **A tuple is structural**, like a record. It has no declaration, no
  `Tuple2` family, and no limit on the number of members.
- **A tuple is built by its literal and destructured by a pattern**, and
  by nothing else. There is no `pair.0`.
- **A tuple never unifies with a record.** `{_0: Nat, _1: Str}` is an
  ordinary record with odd field names.
- **A tuple has `equals`, `cmp`, `to_str` and `hash_into`** without
  declaring them. Each uses its members' own, in position order. `cmp`
  compares the first members and continues to the next only on a tie. So a
  tuple is a sort key and a compound map key with nothing declared.
- **A function taking one tuple** writes the tuple inside the parameter
  list, `((Nat, Bool)) -> (Bool, Nat)`, since a function type's parameters
  are parenthesized too.

## Rationale

### Why have tuples when records exist?

Some pairs have no names worth inventing. `zip` returns pairs of an `a` and
a `b`. Calling them `{first, second}` or `{left, right}` adds words that say
nothing, and each library would pick different ones. A tuple lets the
caller name the parts where it destructures them, `|(key, value)| ...`,
which is where the names mean something. The cost is a second product type
to learn. Records stay the default when the parts have meaning, and
especially when a value travels far from where it was built.

### Why must a tuple have two or more members?

One value in parentheses is grouping, as everywhere else. A one-member
tuple would need a spelling of its own, and Python's and Rust's `(x,)` makes
a trailing comma change what an expression is. Faun allows a trailing comma
in every sequence, so it rejects `(x,)` instead of giving it a meaning.

With `{}` as the unit, the arities have no gap: every tuple has two members
or more, and `()` is never a value. A value that needs a structural wrapper
of one field uses a record, `{value: a}`.

### Why is there no `pair.0`?

A position says nothing at the site that reads it: `result.2` does not say
what the third member is. A pattern names each part where it is used. Once
a part deserves a lasting name, the value deserves to be a record.

Ori had `.0` and dropped it. It added nothing a pattern did not already
say, and inference paid for it: `|t| t.0` needs a type for "a tuple of some
length whose first member is an `a`", an open tuple, which nothing else
needs. The cost is a destructuring line where a projection would have been
shorter.

### Why do tuples never unify with records?

One is positional and the other is named. If a tuple were a record with
numbered fields, a pair would have fields and row polymorphism would apply
to tuples, which brings back the open tuples the previous answer avoids.
Keeping them separate also keeps their members separate: a tuple has `cmp`
and a record does not.

### Why does a tuple have `cmp` when a record does not?

A tuple's positions are an order its author wrote, so comparing first
members first is the only reading. A record's fields have no order
([records](records.md)). So a tuple is how a program sorts records by
several keys, `people.sort_on(|p| (p.surname, p.name))`, and keys a
`SortedMap` by two values. `Descending`, from `import std {Descending}`,
reverses one position and keeps the others ascending, which reversing the
sorted list cannot: `counts.sort_on(|(word, n)| (Descending(n), word))` is
the most frequent first, ties by word. A tuple whose order should mean
something else becomes a declared type that writes its own `cmp`.

## Related

- [Records](records.md): named products, unordered, with no `cmp`
- [Collections](collections.md): tuples as map entries and keys
- [Pattern matching](../forms/pattern-matching.md): destructuring tuples,
  and coverage over several values
- [Operators](../forms/operators.md): `cmp`, and how `<` reads it
- [Functions](functions.md): parameters, and why a function type's are
  parenthesized
