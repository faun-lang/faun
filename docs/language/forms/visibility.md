# Visibility

This note is an overview of what each part of a program can see. The rules
are owned elsewhere: export lists and packages by [modules](modules.md),
constructors by [tags](../values/tags.md#constructor-visibility), fields by
[records](../values/records.md), and methods by [methods](methods.md#visibility).

## The levels

| Level   | Sees                                                                 |
| ------- | -------------------------------------------------------------------- |
| module  | everything it declares, and what it imports                          |
| package | what each module's `export {…}` lists, which its siblings may import |
| world   | what the root module exports, which other packages may import        |

A module's export list is its whole interface. A facade is a module that
imports a subset from its siblings and exports only that, which the root
then exports ([modules](modules.md#exports)).

## What each kind of name shows

- **A top-level definition** is private unless the export list names it.
- **A type** has three forms
  ([tags](../values/tags.md#why-not-mark-visibility-at-the-declaration)):
  - an alias, `Point = {x: Nat, y: Nat}`, is transparent: it is another
    name for the shape;
  - an open type, `:` exported as `T.*`, publishes its constructors;
  - a sealed type, `:` exported as `T`, keeps them.
- **A sealed type hides its representation** outside the module, whatever
  the constructor carries: its values cannot be built, matched, or have
  their record's fields read or copied by an update. Qualifying a
  constructor, `Failure.NotFound`, does not reach it, and an import or
  re-export cannot write `T.*` for a type exported as `T`.
- **Fields follow the constructor**
  ([records](../values/records.md#why-do-fields-follow-the-constructor)).
  A field read in an unsigned definition, `x_of(v) -> v.x`, is judged by
  the module that wrote it, so a library's own generic read works on its
  sealed type and an importer's does not.
- **A method has no visibility of its own.** Whoever has a value can call
  every method of its type. A helper that should stay private is a
  top-level definition the module does not export.
- **A field and a method may share a name**
  ([methods](methods.md#type-blocks)). `p.count` reads the field and
  `p.count()` calls the method, so the getter `count(c) -> c.count` reads
  its field. Where the field is hidden, `p.count` is an error whose help
  calls the method.
- **An `expect` lives in its module** and sees its private definitions, so
  nothing is exported only to be tested
  ([modules](modules.md#why-are-tests-expects-in-the-module)).

## What there is not

- No `pub` or `private` keyword. The export list decides.
- No visibility for a single field or method.
- No level between module and package, such as protected, friend or
  internal.

## Considered and rejected

- **Markers on definitions, such as `pub`.** An export list is the module's
  whole interface, so adding a definition never widens it
  ([modules](modules.md#why-must-a-module-list-its-exports)).
- **Two declaration operators for sealed and open.** Two operators cannot
  name three forms, and the export list is where a reader already looks
  ([tags](../values/tags.md#why-not-mark-visibility-at-the-declaration)).
- **Markers on fields.** They would add a third place to decide visibility
  for an uncommon case, which a getter covers
  ([records](../values/records.md#why-do-fields-follow-the-constructor)).
- **A third export form, `T.fields`,** readable but not constructible.
  Deferred: it could be added if getters pile up.
- **A sealed type's fields readable outside,** as before 2026-12-16. A
  caller could depend on a representation the module did not publish, such
  as the slots and index inside the standard library's `Map`.
- **Refusing a field and a method of the same name.** It would force a
  sealed type to rename its natural getter.
- **Calling a method of one parameter without parentheses,** with a method
  winning over a field of its name. Both were tried on 2026-12-16 and
  dropped. The shorthand made a bare `p.count` ambiguous between a field
  and a method, and the rule that settled it made the natural getter
  `count(c) -> c.count` call itself forever
  ([methods](methods.md#why-does-a-dot-without-parentheses-never-call-a-method)).
- **Module names as namespaces,** `combinatorics.permutations`. A name
  would have two spellings, and types already group what belongs to them
  ([modules](modules.md#why-are-module-names-not-namespaces)).
- **Wildcard imports.** A dependency's new export could break an importer
  that declares the same name
  ([modules](modules.md#why-no-wildcard-imports)).
- **Private methods.** No note gives a reason. The one in
  [methods](methods.md#visibility) is that a private helper is a top-level
  definition the module does not export.

## History

- **2026-12-16:** a field and a method of the same name came to be reached
  each by its spelling. Before, `p.count` could call a method of one
  parameter, and for part of the day a method won over a field.

## Related

- [Modules](modules.md): export lists, imports, packages and `expect`
- [Tags](../values/tags.md): constructors and the three forms of a type
- [Records](../values/records.md): fields, updates and generic reads
- [Methods](methods.md): type blocks, getters and derived members
- [Style](../../development/STYLE.md#getters-and-setters): getters and `with_` setters
