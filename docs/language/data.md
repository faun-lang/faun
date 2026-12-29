# Data

Faun has two ways to combine values, and each has a structural and a named
form:

|                | Structural: exists by being written | Named: declared with `:`   |
| -------------- | ----------------------------------- | -------------------------- |
| one of several | a tag, `[Empty, Invalid(Nat)]`      | `Light : [Low, High]`      |
| all of several | a record or a tuple                 | `Point : {x: Nat, y: Nat}` |

Use the structural form until a type needs methods or a guarantee. Structural
types suit values that pass between functions, especially failures. Use a named
type for something with an identity of its own.

No value contains a function
([why](functions.md#why-are-functions-never-stored)).

## Tags

A tag is a capitalised word with or without values, `Missing`,
`Invalid(3)`. It needs no declaration and belongs to no module. A tag without
values has no parentheses, so `Missing()` is an error.

- Each `?` adds its failures to the row in the function's result, so you don't
  have to declare a type that lists them all. A tag in two rows must carry the
  same types.
- A body can return only the tags in its result's row. A caller can use the
  result where a row with more tags is expected.
- A row in a parameter lists the tags that the definition handles. `[A, *]` also
  takes other tags, and the body then needs a catch-all.
- A test can name only a tag that its value can have. The compiler accepts
  `xs.first() is Error(Empty)` and catches a typo such as `Error(Emtpy)`.

## Declared types

`Light : [Low, High]` creates a type and its constructors. `Email : Str` is
short for `Email : [Email(Str)]`, a wrapper. A declared type never equals a
structural one of the same shape.

A constructor's word belongs to its type in the module that declares it, or
imports it, with `T.*` or by itself. Every module has `True`, `Lt`, `Ok` and the
others of `Bool`, `Order` and `Result`. So:

- any other capitalised word is a structural tag, unless it names a type;
- if two types have the same word, write it with its type, `Match.Failed`;
- inside a type's block, a word that the type declares is that type's.

An export decides who may build and match a type
([modules](modules.md#exports)).

## Records

A record is a set of named fields without an order: `{name: "Ada", age: 36}`.
`{}` is the unit value.

- `{x, y: 1}` takes `x` from the name in scope, and is short for `{x: x, y: 1}`.
  A pattern has the same two forms: `{before: name, after: rest}` binds `name`
  and `rest`.
- `v.name` reads a field. To read one of a declared type, the type of `v` has to
  be known there. If it is not known, the compiler takes `v` to be a record, or in
  the block of a type with that field, that type.
- `{age: 37, *person}` is a copy with a field replaced. It can't add a field. To
  replace a field of a nested record, write its path:
  `{asm.macros: m, *cursor}`.
- `{ticks: .add(1), *m}` is short for `{ticks: m.ticks.add(1), *m}`. The section
  reads the field's old value. It works after a path too, as in
  `{request.body: .concat(piece), *talk}`. A section can't contain an operator,
  so `m.ticks + 1` is written in full. A `?` in it returns from the function, as
  it does in any other field.
- The fields of an update are evaluated in order, and then the record it copies.
  If a field has a section, the record is evaluated just before the first one.
- To update a wrapper, name it: `Point({x: 1, *p})`. Braces alone always mean a
  record.

### Record builders

`f.{a: x, b: y}` builds a record a field at a time with `f`, a function that
combines two values with a function:

```ruby
expect Result.map2.{width: Nat.from_str("3"), height: Nat.from_str("4")} ==
  Ok({width: 3, height: 4})
```

The builder combines the fields with calls of `f`, in the order written. The
result here is `Ok` of the record, or the first `Error`. You can use any
function whose type fits those calls: `List.map2` zips, and the command-line
library's `Match.sequence` reads options. A field named `_` is combined and left
out of the record, for a step whose value nothing reads. Write the record in the
builder itself, with two fields or more. A record that is bound to a name won't
do, because its fields have no order and a builder needs one.

## Tuples

A tuple is two or more values by position, `(1, "a")`. Destructure it with a
pattern. There is no `pair.0`, because a name tells the reader more than a
position. Use a tuple where names would say nothing, and as a sort key:
`people.sort_on(|p| (p.surname, p.name))`. `Reverse`, from `faun`, reverses the
order of one position.

## What every value can do

|             | record, no `*` | tuple | closed row | declared type                                |
| ----------- | -------------- | ----- | ---------- | -------------------------------------------- |
| `equals`    | yes            | yes   | yes        | when it [asks](functions.md#derived-members) |
| `inspect`   | yes            | yes   | yes        | when it asks                                 |
| `hash_into` | yes            | yes   | yes        | when it asks                                 |
| `compare`   | no             | yes   | no         | when it asks                                 |

What is inside must have the member too. So `compare` cannot be derived for a
type that contains a record or a row, and has to be written.

A record has no `compare`, because nothing says which field comes first. Its
fields are written and hashed in the order of their names.

A tag is hashed by its name and then by its values. Its place in the row is not
hashed, because a `Map([A], Nat)` can be returned as a `Map([A, B], Nat)`. That
converts the keys and keeps the index.

## Why?

- **Why does a constructor own its word?** A word then means one thing in a
  module, and you can tell what by reading from the top of the file. Faun once
  chose by the type expected, and declaring a type silently changed code below
  it. Now a declaration can only cause an error.
- **Why does a declared type not pass where its record is written?** You declare
  a type to tell it apart from others. Removing a constructor silently would be
  the only implicit conversion in the language. An update that did this was
  tried and removed.
- **Why can a record's rest not be named?** With a name, a signature could say
  that two records share unknown fields, but the function couldn't do anything
  more with them. A definition that returns the record it was passed writes its
  result as `_`.
- **Why do tuples never equal records?** A pair would then have fields, and
  inference would need tuples of unknown length.
