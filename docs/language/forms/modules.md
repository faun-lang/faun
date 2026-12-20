# Modules

This note owns how a Faun program is divided into files and packages:
modules, `import` and `export`, the prelude, `package {}` headers and their
dependencies, and `expect`, which writes a module's tests and a definition's
examples. What a type's export hides is shared with [methods](methods.md)
and [tags](../values/tags.md).

## Modules and imports

Every file is a module. A module imports names from another by its path, and
names each one it takes.

- **A path is read from the package's root,** the directory of its root
  module. `import a.b {…}` finds `a/b.fn` or `a/b/b.fn`, and is rejected as
  ambiguous where both exist. A module in `sub/` imports its sibling as
  `sub.other`.
- **An import names what it takes.** `{boxed: make}` binds `boxed` as
  `make`, and `T.*` takes a type's constructors with it. There is no
  wildcard. A name both imported and declared in one module is rejected.
- **An import with no braces,** `import combinatorics`, takes the module
  itself, so that the module can export it. A module's name gives no access
  to its contents: there is no `combinatorics.permutations`.
- **Imports form no cycle.**
- **The prelude is in scope in every module without an import.** It is what
  the standard library's `prelude.fn` exports. It has the constructors of
  `Bool`, `Order` and `Result`, and not those of `Nat`, `Int` and `List`,
  which `std` exports. A module may not declare a type that the prelude has.
- **The rest of the standard library is imported from `std`,** a package
  like any other. `std.host` is the one special path, the target's host
  module.

## Exports

- **A module exports only what `export {…}` lists.**
- **A type exported as `T`** takes its methods with it and keeps its
  constructors private, and with them its record's fields. Exported as
  `T.*`, its constructors and fields are public
  ([records](../values/records.md)). An import or a re-export of such a
  type writes `T`, since `T.*` names constructors it cannot see.
- **A private constructor cannot be forged.** Qualifying it,
  `Failure.NotFound`, does not reach it, and a structural tag of the same
  spelling is not one.
- **A module may export what it imported,** a module included.
- **Within a package, a module's exports are what its siblings may import.**
  To other packages, only the root's exports are public: its names, and the
  modules it exports.
- **A facade** makes a module public with fewer names than its siblings use:
  a module that imports the subset and exports only that, which the root
  then exports.

## Dividing a library

A module is small and mainly contains one type: the type, its methods, and
what exists only to serve it, such as its error type. A function that
belongs to no one type goes where it is used, or in the root.

The library's root module imports its siblings and exports the public
surface, so a user imports from one place and the layout behind it can
change. A sibling exports a type with its constructors where another
sibling must build its values. The root exports it sealed.

Two types that refer to each other share a module, since imports cannot
form a cycle.

## Packages

A package is its root module's directory and every module it imports from
there. Its root may begin with a header, `package { … }`, a record of
optional fields:

- `uses` names the packages it depends on, each by a module base relative
  to the header's file, or by a [URL](#url-dependencies).
- `test_uses` names those that only its expectations need.
- `faun` is the language version it is written for, `MAJOR.MINOR`.

A file needs no header: a script with no dependencies is one file. Only a
package's root module has a header.

The name on the left of a dependency is the depending package's choice. Any
module of the package may then import that name, which is the dependency's
root module. A dependency's inner modules are private unless its root
exports them. A dependency resolves its imports from its own root, with its
own header's dependencies, wherever it is on disk.

Whether a package is an application is whether its entry defines `main!`.

### Language versions

Each package is read by its own version's rules, as Rust reads an edition
and Go its `go` line, so one build mixes packages written for different
versions. A version newer than the compiler's is rejected. A header without
`faun` is read by the running compiler's version.

No language change has needed a version yet, so every version up to the
compiler's is read alike. The version is a request to whichever compiler
runs, not a pin of one.

### Test dependencies

A package's test code is its expectations and what only they reach. Its
real code is the rest. Real code that names something only a `test_uses`
package provides is rejected.

A dependency's own `test_uses` take no part in choosing versions, so its
test tooling never changes what the packages that depend on it build with.

### URL dependencies

A dependency may be an `https` URL to a bundle, a `.tar.zst` file named by
the BLAKE3 hash of its bytes, as in Roc.

- The compiler hashes the bytes it downloads and rejects a bundle whose
  hash differs from its name, so a URL always names the same contents.
- `faun bundle PATH` writes the bundle of the package at `PATH`: its root
  module, every module it imports, and its license files. Bundling a
  package twice writes the same bytes. It writes the compiler's language
  version into a root header that has none. A package that depends on
  another by a path cannot be bundled.
- A fetched package is stored in the user's cache by its hash, read-only
  and shared by every project. A build whose packages are all cached uses
  no network. `faun fetch PATH` downloads every dependency in advance.
- Downloads are limited in size, in redirects, and to `https`, except
  `http` to `localhost` for testing.

A URL may contain one version, `MAJOR.MINOR.PATCH`, before the hash. Two
URLs that differ only in version and hash are versions of one package.
Where a build depends on one package more than once, versions choose which
copy is used:

- Versions with different majors are different packages, and both are
  used. Below `1.0.0` the minor is the major.
- Versions with one major are compatible, and the build uses the highest
  that the dependency graph mentions, everywhere.
- The package being built uses its own dependencies as written. A higher
  version wanted deeper in the graph is an error that shows the chain of
  dependencies that wants it.
- A URL with no version is its own package.

Two packages used side by side, such as two majors of one library, have two
sets of types: a `Pcg32` from one is not a `Pcg32` from the other.

`faun uses PATH` prints the dependency graph, marking a version chosen in
place of the one written. Vendoring a dependency is unpacking its bundle
beside the package and writing its path in place of the URL.

## Expectations

`expect` followed by a `Bool` expression or a block is a claim that a
module makes about its own definitions.

- **It is type-checked as a definition is,** whenever its package is
  checked. It may use the module's private definitions. It is pure, and no
  program can name it.
- **`faun test PATH`** evaluates every expectation of every module in the
  package at `PATH` and reports each that is false. The expectations of the
  packages it depends on are theirs to test.
- **An expectation whose last line is a comparison** shows each side where
  it is false, by its `inspect`, as Rust's `assert_eq!` does. Any other
  reports only that it is false.

### Examples

An `expect` directly beneath a definition, or beneath another of its
examples, with no blank line between, is an example of that definition. The
standard library's source, `std/`, is written this way.

- **An example is an expectation and nothing more.** What it adds is a
  name: a failing one reports which definition it is an example of.
- **A method's examples are written in its type's block,** beneath the
  method. They are read as though written after the block, so an example
  calls a method as a caller does. An `expect` in a block with no method
  directly above it is a test of the type, run the same way.
- **`faun docs` shows them** on the definition's page, by the same rule
  ([documentation websites](../../compiler/documentation.md)).

## Open questions

- **A warning for a `uses` dependency that only test code reaches.**
- **Leaving a dependency's expectations unchecked,** so that its
  `test_uses` packages are not fetched.
- **`faun bump PATH`,** which would compare a package's exported interface
  with its previous version's and say whether the change is major, minor or
  patch.

## Rationale

### Why are imports absolute?

So a module has one name everywhere in its package. With imports relative
to the importing file, `main.fn` and `bots/random.fn` would name `throw`
differently, and moving a file would change the imports inside it. Read
from the root, moving a file changes only the imports that name it. The
cost is the full path from the root, `sub.other`, even for a sibling.

### Why no wildcard imports?

Every name a module uses is declared in it, named in one of its imports, or
the prelude's, so where a name comes from is found at the top of the file.
And since a name both imported and declared is rejected, a wildcard would
let a dependency break its importers by exporting a new name that an
importer already declares. The cost is a longer import line.

### Why must a module list its exports?

So that adding a definition never widens what other modules can depend on.
A helper is private until the export list says otherwise, and the list is
the module's whole interface. A type's constructors are a second decision,
`T` or `T.*`, because exposing a representation is not the same as exposing
a type. `Str` is exported without its wrapper, so other modules build text
only through literals and `Str`'s own methods. A record's fields are part
of its representation, so they follow the constructor: a field that could
be read outside would publish what `T` keeps.

The cost is keeping the list in step with the module, and writing a method
for anything a caller needs that a hidden constructor would have provided,
a getter for a field included.

### Why does exporting a module make it public?

So that one list, the root's exports, is a package's whole public surface,
for names and modules alike. A module's own exports are what its package
may use, and the root's exports are what other packages may use. That
gives two levels of visibility without a keyword for either. Public paths
follow exports and not files, so a module that the root does not export
can move without breaking anyone.

### Why are module names not namespaces?

So that a name has one spelling. With `combinatorics.permutations` beside
`import std.combinatorics {permutations}`, code would mix both. Types
already group what belongs to them, `List.range` and `Map.empty`, so a
module would mostly qualify what a type already does. The cost falls on
generic names that two modules share, which an import renames: `{product:
power}`.

### Why is the prelude its own module?

So that what every program sees is chosen, not inferred. The root's exports
are the package's public API, and a type can be public without being in the
prelude. Adding a name to the prelude is one line in one file, and a
deliberate one.

### Why does the prelude leave out the constructors of numbers and lists?

Because a program rarely needs `Zero`, `Succ`, `Pos`, `NegSucc`, `Nil` or
`Cons`, and may want the words for itself. Numbers and lists have a syntax
of their own, `0`, `5`, `[]` and `[x, *rest]`, which both builds and matches
them. With the constructors in the prelude, an unsigned `Err(Zero)` was an
error containing the number 0, and a tag named `Zero` needed a signature to
be one. Now `Err(Zero)` contains a tag like any other.

`True`, `Lt` and `Ok` have no other spelling, so `Bool`, `Order` and
`Result` keep their constructors in the prelude.

The cost falls on definitions that recurse on a number. Without `Succ`, a
clause for `0` comes first and the next writes `left - 1`. A match on `Pos`
and `NegSucc` becomes a guard and `abs`. Where a constructor reads better,
import it: `import std {Succ}`.

### Why no import cycles?

Each module is loaded after the modules it imports, so a program's modules
form layers that can be read from the bottom up. The recourse for two
modules that need each other is a third that contains what they share. The
cost falls on types that refer to each other: they share one module. The
standard library's types refer to each other across files, which works
because every module sees the prelude without importing it.

### Why a module for each type?

So that what a type is, everything it does and everything that can break it
are read in one file, and a change to one type touches one module and the
modules that use it. A module of several types grows in every direction at
once, and its imports and exports say less about what depends on what.

The cost is more files, and an import line in each that names its
neighbours. The root module keeps that from reaching the library's users.

### Why `package {}` headers with path dependencies?

A package should mean the same wherever it is. Its root's header contains
its whole dependency map, its imports are read from its own root, and its
inner modules are hidden from whoever depends on it. So a library can be
copied beside a program, or under it, without a line inside it changing.
The depending package names each dependency, so two libraries with one name
need no change to either.

A path dependency is read as it is, with nothing fetched, hashed or chosen.
The cost is that a path's surroundings are part of the package: moving a
library changes the paths of everything that depends on it. A URL
dependency is the recourse.

### Why URLs named by hash, and Roc's versions?

A path dependency works only on a computer that has the library at that
path. A URL named by a hash works everywhere: the header names exact bytes,
and whatever the server returns, what is read is what the hash says. Roc
has shipped this design, and following it borrows its answers: which bytes
to hash, how a shared cache survives two builds at once, how big a download
may be, and where a redirect may lead.

The bundle is written by `faun bundle`, not by a forge, because the
archives a forge generates are not stable bytes. GitHub's changed
compression in 2023 and broke every pinned hash of them.

There is no lock file. One is needed where a manifest asks for a range,
`^1.2`, and a resolver searches for versions that satisfy every range,
which is NP-complete in general. A URL names one version, so there is
nothing to search: the highest version mentioned in each compatible group
is a rule anyone can apply by hand, as Go's minimal version selection
showed. Merging compatible versions keeps one library's types one set of
types across a program.

The cost is that the compiler reads versions, so a library that breaks its
interface in a minor release breaks the packages that depend on it. `faun
bump`, when built, is the check against that. The compiler never chooses a
version newer than one that some header wrote, so upgrading is an edit to a
header.

Fetching runs nothing: a Faun package has no build script. A hash that
matches says only that these are the bytes the header's author chose, not
that they are safe.

### Why a header of fields, with a language version?

A bundle never changes, so every header ever bundled must be readable by
every later compiler. A record of named fields leaves room for more. The
fields are few because Faun has no registry and no build steps: a package's
name is its importer's choice and its version is in the URL.

The language version lets a frozen package outlive language changes.
Without one, a name added to the prelude breaks every package that declares
its own, including bundles that nobody can edit. A missing version means
the running one, unlike Rust, where a missing edition is the oldest, so a
script never needs a header. `faun bundle` writes the version, so bundles,
the only packages that cannot be fixed, always have one. The cost is that
every rule a version changes stays in the compiler for older packages.

### Why is `test_uses` listed, and not inferred?

The compiler computes what test code reaches either way. Inferred, a test
helper called once from real code would become a dependency of every
package that depends on this one, and its version mentions would change
their builds silently. Listed, that call is an error, and changing what a
package requires of its dependents is always an edit to its header.

### Why no override of a dependency deep in the graph?

Cargo's `[patch]` and Go's `replace` are omitted, both as a field and as a
flag. A newer version is used by mentioning it, since the highest mentioned
is chosen. A fork is a vendored copy, with the packages between it and the
root vendored too. An override can be added when a case needs it.

### Why are tests `expect`s in the module?

A test beside what it tests is read with it, kept in step with it, and sees
its private definitions, so nothing is exported only to be tested. An
expectation is a definition, so a test that no longer type-checks is an
error under `faun check`. And a test is only a `Bool`, so no test
framework, assertion library or runner protocol is needed.

The cost is that a failing expectation shows the values that made it fail
only where its last line is a comparison. An expectation is also pure, so a
test of effects is a program of its own. Property tests are a library,
`examples/libraries/proptest`.

### Why are examples expectations beside a definition?

So that what a definition's documentation shows is true. An example is
type-checked with the module, run by `faun test`, and fails beside what it
shows when the definition changes. The association is a rule about where an
`expect` stands, not a second syntax, so an editor, the grammar and a
formatter already read it.

The cost is that a blank line decides whether an `expect` is an example or
a test. Go's doc comments follow the same rule. The recourse is that only a
name changes: an `expect` on the wrong side of a blank line still runs, and
its failure is labelled differently. A blank line decides nothing else, so
an `expect` in a method block with no method above it is a test of the
type, not an error.

Placing it alone, with no blank-line rule, would make every test written
below a definition its example: about four hundred of the `expect`s in this
repository's examples are tests that follow a definition after a blank
line.

### Why not examples in comments, run by extracting them?

Rust, Elixir and Python do this. An example is then code in the comment's
language: an editor sees it as text, the type checker reaches it only after
a tool extracts it, and a separate runner evaluates it. Languages without
that pipeline show examples that nothing checks. Roc's reference says to
write an example that should be checked a second time, as a top-level
`expect`. Faun has `expect` already, so the copy in the comment is the one
to drop.

### Why not a block of examples belonging to the definition?

Pyret's functions may end in a `where:` block of tests named after the
function. In Faun it would be a new form that contains nothing `expect`
cannot. A definition is clauses, each a line, with nothing to end, and
`where` already introduces a signature's bounds.

Go names the association: `ExampleSplit` is an example of `Split`. Naming
the definition, as `expect split: ...` might, would survive a blank line.
It is a second spelling of `expect` that must be kept in step with the
name, and an example's own call already says what it shows.

## History

- **2026-11-22:** an `expect` directly beneath a definition became its
  example. Before, a definition's examples were prose in its comment.
- **2026-11-27:** a library came to divide into a module for each type.
- **2026-12-06:** the constructors of `Nat`, `Int` and `List` left the
  prelude.
- **2026-12-16:** a type exported as `T` keeps its record's fields in its
  module.
- **2026-12-20:** an `expect` in a method block with no method directly
  above it stopped being an error, so that a blank line changes no
  program, and the parser stopped deciding which `expect`s are examples.

## Related

- [Visibility](visibility.md): an overview of what each part of a program
  sees
- [Methods](methods.md): what exporting a type exports of it
- [Tags](../values/tags.md): constructors, structural tags, and why a tag
  cannot forge a sealed type
- [Effects](effects.md): `std.host`, `main!` and the capabilities a program
  is passed
- [Computation](../computation.md): what the compiler may evaluate before a
  program runs
