# Warnings and lints

A fault in a program is an error, a warning or a lint, by what it says
about the code:

- **An error:** the program could never be what was meant. It does not
  compile. A clause that cannot run is one.
- **A warning:** a fact that is fine for the next five minutes, but not in
  finished code. The program still compiles and runs.
- **A lint:** one spelling is better than another. That is a matter of
  taste, so the compiler says nothing, and a linter or a command that
  rewrites the code can. No linter is built yet.

## Warnings

A warning is certain: it states a fact about the code, never a guess at
what was meant. So there are few of them, and no levels, settings or
comments that turn one off. Each has a spelling that says "I meant this" in
the code itself, such as a leading `_`.

Warnings are shown only when there are no errors, and only for the
package's own modules, because a reader cannot fix a dependency. The first
twenty are shown. `check`, `build`, `run` and `test` take `--deny-warnings`,
which fails after showing them, for a build that checks finished code.

The warnings that are built, each with its exact words, are the programs in
`crates/cli/tests/warned`. They cover a binding, an import or a definition
that nothing uses, a name bound to itself, a `Result` dropped on a line of
its own, a `dbg` left in, and a test or an expectation that is always
true. The exemptions each
have a reason:

- **Parameters, and the names in a test or an arm,** are not unused
  bindings, because they say what a shape contains.
- **A dropped `Result` of the console's printing effects** is not reported,
  because every small program calls them
  ([effects](../language/forms/effects.md)).
- **In a generic definition, only a caller may decide that a line is a
  `Result`.** One that nothing calls gets no warning.
- **An import that only inference needs,** to decide whose method an
  unknown value has, is used. So is an import of a module of the same
  package, because the import is what runs its expectations.
- **A package with neither exports nor `main!`** gets no warning of an
  unused definition, because it is still being written.

Not built: a warning of a file name some host cannot create
([files](../language/effects/README.md#files)).

## Lints

Nothing here is built. Each is a choice the compiler leaves open and a
linter should make.

Forms with a plainer spelling:

- a test against a literal, written as `==`
- a two-arm `is` ending in `_`, written as an `if`
- a many-way `is` on a bare parameter, written as clauses
- neighbouring clauses with the same head, or alike but for the constructor
  they match, written as one clause
  ([pattern matching](../language/forms/pattern-matching.md))
- a recursion over a list that is one of the list's methods already
  ([iteration](../language/iteration.md))
- a lambda that only reads a field of its parameter or applies one
  arithmetic operator to it, written as a section
  ([functions](../language/values/functions.md)). A comparison stays a lambda, which
  reads better than the section does.
- a conversion where a numeral would do, redundant parentheses, a doubled
  prefix, and a comparison with `True` or `False`
- a library call with a shorter name for the same thing, such as a fold
  that is a sum
- a power reduced by hand, where the compiler reduces `pow` under a
  remainder at each step ([numbers](../language/values/numbers.md))
- a record copied into a tuple and back only to be ordered, written as a
  sort by a key

Style:

- walks nested past a depth that a style chooses. The compiler rejects no
  depth.
- a number standing for no limit, such as a large power of two, written as
  a tag that says so
