# Modules

This note owns how a Faun program is divided into files and packages:
modules, `import` and `export`, the prelude every module sees, `package {}`
headers and their dependencies, and `expect`, the tests a module holds and
the examples a definition shows. What
a type's export hides of it is shared with [methods](methods.md) and
[tags](../values/tags.md).

## Modules and imports

Every file is a module. A module imports names from another by the other's
path, and names each one it takes. From the arena example's
`bots/random.fn`:

```ruby ignore
export {RandomBot}

import pcg {Pcg32}
import throw {Throw}
```

`import a.b {…}` finds `a/b.fn` or `a/b/b.fn`; where both exist, the import
is rejected as ambiguous. A path is always read from the package's root, the
directory of its root module. So `bots/random.fn` imports `throw`, which
lies at the root, by the same spelling `main.fn` uses, and a module in
`sub/` imports its sibling as `sub.other`; a bare `other` is not found.

An import names what it takes. `{boxed: make}` binds `boxed` as `make`, and
`T.*` takes a type's constructors with it, as in
`import std.host {Host, Files, File, Mode.*}`. There is no wildcard: `{*}` does
not parse. A name both imported and declared in one module is rejected, with
the advice to import it under another name.

An import with no braces, `import combinatorics`, takes the module itself,
bound by its last name, so that the module can export it. A module's name
gives no access to what is inside it: there is no
`combinatorics.permutations`, and a name is always used bare, after an
import names it. A module's name shares the values' namespace, so a
declaration or import of the same name is rejected rather than hiding it.

The prelude is seen by every module without an import: `Bool`, `Nat`,
`List`, `Str`, `Map` and the rest, what the standard library's `prelude.fn`
exports. It has the constructors of `Bool`, `Order` and `Result`, but not
those of `Nat`, `Int` and `List`
([why](#why-does-the-prelude-leave-out-the-constructors-of-numbers-and-lists)),
which `std` exports. A module may not declare a type the prelude has, so a
name added to the prelude is one a
[language version](#header-fields-not-built) admits. The rest of the
standard library is imported from `std`, a package like any other:
`import std.combinatorics {permutations}`. `std.host` is the one special
path, the target's host module.

A capitalised word that is not a constructor in scope is a tag
([tags](../values/tags.md)). Where the type expected has a constructor of
that name, and `std` or a module already imported from exports it, the error
gives the import:

```text
error: constructor `Succ` is not imported
  |
2 | pred(Succ(n)) -> n
  |      ^^^^^^^
  |
  = help: import it: `import std {Succ}`
```

Imports form no cycle. A module importing one that imports it back, directly
or through others, is rejected: "this import creates a cycle".

## Exports

A module exports nothing it does not list. `export {…}` names what other
modules may import, as the arena's `arena.fn` does:

```ruby ignore
export {Player, Tally, Score, play, pairs, tournament}
```

Importing anything else is rejected: "`helper` does not export `one`".
A type exported as `T` takes its methods with it and keeps its constructors
private. Exported as `T.*`, its constructors are public, and an importer
may take one alone, `import std.host {Read}`. A private constructor cannot
be reached by qualifying it, `Failure.NotFound`, and a structural tag of the
same spelling is not one, so another module cannot forge the type's values.
An alias owns no constructors, so `export {Numbers.*}` of an alias is
rejected, and a name the module cannot see cannot be exported.

A module may export what it imported, a module among them. The standard
library's `prelude.fn` imports `bool {Bool.*}` and its siblings, and its
export list is the prelude; the package's root imports the prelude's names,
the constructors the prelude leaves out and the module `combinatorics`, and
exports them all.

Within a package, a module's exports are what its siblings may import. To
other packages, only the root's exports are public: its names, and the
modules it exports, whose own exported modules are public in turn. So
`import std.combinatorics {…}` works because the root exports
`combinatorics`, and `import std.mixer {…}` is rejected, because it does
not, though `mixer.fn` exports names its siblings use.

A package that wants a module public with fewer names than its siblings use
puts a facade in front of it: a module that imports the subset from the
implementation and exports only that, which the root then exports.

## Dividing a library

A module is small and mainly carries one type: the type, its methods, and
what exists only to serve it, such as its error type or a private record
its methods pass between them. A chess library has a `square` module for
`Square`, a `file` for `File`, a `rank` for `Rank` and a `position` for
`Position`, with the position's `FenError` beside it, rather than one
module of squares, files, ranks and directions. A function that belongs to
no one type goes where it is used, or in the root, as the chess library's
`perft` does.

The library's root module imports its siblings and exports the public
surface, as the standard library's root does, so a user imports from one
place and the layout behind it can change without changing their imports.
A sibling exports a type with its constructors where another sibling must
build its values; the root decides what the library exports, and exports
it sealed.

Two types that refer to each other share a module, since imports cannot
form a cycle. A type whose methods are all helpers to one other type may
live with that type; a type a user names in a signature gets a module of
its own.

## Packages

A package is its root module's directory and every module it imports from
there. Its root may begin with a header, a record of fields, each optional:

```ruby ignore
package {
  faun: "0.1",
  uses: {
    md5: "../libraries/md5/src/md5",
  },
  test_uses: {
    proptest: "../libraries/proptest/src/proptest",
  },
}

import md5 {md5_hash}
```

- `uses` names the packages it depends on, each by a module base relative
  to the header's file.
- `test_uses` names those only its expectations need, in the same way.
- `faun` is the language version it is written for, `MAJOR.MINOR`.

A field the header does not have, one written twice, or one holding the
wrong kind of value is rejected. A file needs no header at all: a script
with no dependencies is a file and nothing more.

The name on the left of a dependency is the depending package's choice: the
arena calls the random-number library `pcg`. Any module of the package may
then import that name, which is the dependency's root module.

- A dependency's inner modules are its own unless its root exports them:
  `import shapes.area {square}` works where `shapes.fn` has `import area`
  and `export {area}`, and is rejected otherwise.
- A dependency's modules resolve their imports from its own root, with its
  own header's dependencies, wherever it sits on disk.
- Only a package's root module has a header; one in an inner module is
  rejected, and so is a name depended on twice, in one field or across
  `uses` and `test_uses`.
- A dependency is a path that must name a module, or a
  [URL](#url-dependencies) that names a bundle.

Whether a package is an application is whether its entry defines `main!`.

### Language versions

`faun` is read the way Rust reads an edition and Go its `go` line: each
package is read by its own version's rules, so one build mixes packages
written for different versions. A version newer than the compiler's own,
the major and minor of its release, is rejected, saying so.

A header without `faun` is read by the running compiler's own version, so
a script or a project of one's own always has the current language and is
fixed by hand when the language changes. A language change that would
break a package, a name added to the prelude among them, applies only to
packages whose version is new enough. No change has needed one yet, so
today every version up to the compiler's is read alike.

The version is a request to whichever compiler runs, not a pin of one:
fetching and running a compiler is left to the tools that install it, a
Nix flake among them.

### Test dependencies

A package's test code is its expectations and what only they reach, a
helper they share included. Its real code is the rest: what its root
exports and its `main!` reach, and any definition nothing reaches. Real
code that names something only a `test_uses` package gives is rejected, at
that name, with the definitions that use it, and the advice to move the
dependency to `uses`:

```text
error: `scaled` uses `double_square`, which is from a test dependency
  --> main.fn:13:14
   |
13 | scaled(n) -> double_square(n)
   |              ^^^^^^^^^^^^^
   |
   = note: only expectations, and definitions that only they use, can use a package in `test_uses`
   = note: `area` uses `scaled`
   = help: move the package of `double_square` from `test_uses` to `uses`
```

A definition reaches the globals, constructors and types it names, and,
since a method is found by its receiver's type, every method of the
package spelled as a member it asks for.

A dependency's own `test_uses` that are URLs are fetched as written and
take no part in choosing versions, so its test tooling never changes what
the packages depending on it build with.

Planned, not built: a `uses` dependency only test code reaches gets a
warning suggesting `test_uses`, and a package checked as another's
dependency has its expectations left unchecked, so its `test_uses`
packages are not fetched at all.

### URL dependencies

This follows Roc's packages. A dependency may be an `https` URL to a
bundle, a `.tar.zst` file named by the BLAKE3 hash of its bytes:

```ruby ignore
package {
  uses: {
    pcg: "https://example.com/pcg/1.2.0/4ZuGvfzgQ8bm8nVz7dLNYRTYHoNeuDLPdrvzeAUm7gwF.tar.zst",
    md5: "../libraries/md5/src/md5",
  },
}
```

- The URL's last segment, before `.tar.zst`, is the hash in base58. A URL
  without one is rejected. After downloading, the compiler hashes the bytes
  it read and rejects the bundle if they differ, so a URL always names the
  same contents, whatever the server does later. A URL with a query or a
  fragment is rejected.
- `faun bundle PATH` makes the bundle of the package at `PATH`: its root
  module, as `main.fn` at the bundle's top, and every module it imports, at
  their paths from the root, with the compiler's language version written
  into the root's header where it has none, and the package's license
  files: those of the nearest directory holding any, from the root's up to
  its repository's root. Every entry is written alike,
  owned by no one and dated to the epoch, so bundling a package twice
  writes the same bytes. It writes the file under its hash, `-o DIR` saying
  where, to be uploaded anywhere that serves static files over `https`. The
  bundle is what is hashed, so what a dependency names is the file its
  author made, never an archive a forge generates. A package depending on
  another by a path is rejected, since the bundle cannot hold it: each is
  bundled, and named by its URL.
- Plain `http` is allowed only to `localhost`, for testing. A redirect is
  followed at most three times, and each place it leads must keep the same
  rule.
- A bundle may unpack to at most 10 megabytes, and everything one command
  fetches to at most 100, and holds only files and directories, each inside
  it. A flag to raise the limits is planned.
- A fetched package is kept in the user's cache, `$XDG_CACHE_HOME/faun/`
  (`~/.cache/faun/` when that is unset, `%LOCALAPPDATA%\\faun\\` on Windows,
  and `$FAUN_CACHE` where that is
  set), under `packages/` and its hash, read-only and
  shared by every project on the computer. A bundle is unpacked into a
  staging directory and moved into place with a rename, so a directory
  named by a hash always holds a whole package; a staging directory a day
  old is left from a killed process and is removed. A build whose packages
  are all cached reaches no network.
- A fetched package is a package like any other: its imports read from its
  own root, its inner modules are its own, and its own header names its own
  dependencies, which may be paths within it or URLs.
- The `faun` command fetches what a package needs before it checks, builds,
  runs or tests it. The compiler itself only reads the cache: fetching is
  the command's.

#### Versions

A URL may hold one version, `MAJOR.MINOR.PATCH`, anywhere before the hash,
as `1.2.0` above. More than one is rejected. Two URLs that differ only in
their version and hash are versions of one package, and where a build's
packages depend on one package more than once, versions choose which copy
is used:

- Versions with different majors, `1.4.0` and `2.0.0`, are different
  packages, and both are used.
- Versions with one major, `2.1.0` and `2.3.1`, are compatible, and the
  build uses the highest the dependency graph mentions, everywhere.
- Below `1.0.0` the minor is the major: `0.3.0` and `0.4.0` are different,
  and `0.3.0` and `0.3.5` compatible.
- The package being built uses its own dependencies as written. A higher
  version wanted deeper in the graph is rejected, showing the chain of
  dependencies that wants it, rather than upgraded silently.
- A URL with no version is its own package, never merged with another.

Choosing is a fixed point, not a search: follow only the chosen versions'
dependencies, take each group's highest mentioned version, and repeat
until nothing changes. A version mentioned only by a package that was not
chosen no longer counts. There is no lock file, because the headers and
this rule decide every package a build reads.

Two packages that are used side by side, two majors of one library or two
URLs without versions, have two sets of types: a `Pcg32` from one is not a
`Pcg32` from the other, and passing one where the other is wanted is a
type error.

#### Commands

- `faun fetch PATH` downloads every dependency of the package at `PATH`, so
  a later build can be offline.
- `faun uses PATH` prints the dependency graph as a tree, each dependency
  by the URL or path its header wrote, marking a package shown before, a
  test dependency, and a version chosen in place of the one written.
- Planned, not built: `faun bump PATH` compares a package's exported
  interface with its previous version's and says whether the change is
  major, minor or patch.

Vendoring a dependency is unpacking its bundle beside the package and
writing its path in place of the URL. A path dependency is read as it is,
never fetched, cached or versioned.

## Expectations

`expect` followed by a `Bool` expression or a block is a claim a module
makes of its own definitions:

```ruby
double : Nat -> Nat
double(n) -> n * 2

expect double(2) == 4
expect (
  doubled = [1, 2, 3].map(double)
  doubled.len() == 3
    & doubled.last().ok_or(0) == 6
)
```

An expectation is checked as a definition is, whenever its package is
checked: `expect 3` is a type error under `faun check`. It may use the
module's private definitions. No program can name one, and it reaches no
host, so it is pure.

`faun test PATH` builds the package at `PATH` with an entry of its own in
place of any `main!`, asks every expectation of every module in the
package, and prints the number that fail and where each was
written. The expectations of the packages it depends on, the standard
library's among them, are theirs to test: a package is tested by running
`faun test` on it.

An expectation whose last line is a comparison, `==`, `!=`, `<`, `<=`,
`>` or `>=`, says what each side was where it is false, by its
`to_str`, as Rust's `assert_eq!` does:

```text
error: this expectation is false
 --> main.fn:4:1
  |
4 | expect double(3) == 7
  | ^^^^^^^^^^^^^^^^^^^^^
  |
  = note: left:  6
  = note: right: 7
```

A side whose type has no `to_str`, or contains one that has none, is not an
error: the note names that type, "`Level` has no `to_str`, so neither side
is shown". Any other expectation, `a == b & c == d` among them, says only
that it is false; each side is evaluated once, as `a == b` works it
out. The test entry prints a record as each expectation is asked, so an
expectation that stops the program, by running out of stack say, is named
as the one being asked. The test suite asks a library's expectations on the
reference interpreter, within 100 million of its steps for the file; one
that runs out of them is named, with what those before it took and the
most of them.

### Examples

An `expect` written directly beneath a definition, below its last line or
below another of its examples, with no blank line between, is an example of
that definition. A comment between them, or the `)` ending a block, keeps
them together; a blank line ends the examples. From the standard `Str`:

```ruby ignore
Str : List(U8).(
  # The pieces between each `separator`, empty ones kept, so there is one
  # more piece than separators. An empty separator leaves the text whole.
  split : (Str, Str) -> List(Str)
  split(text, Str([])) -> [text]
  split(Str(bytes), Str([first, *more])) -> split_into(bytes, (first, more), [], [])
  expect "a,b,c".split(",") == ["a", "b", "c"]
  expect "a,,b".split(",") == ["a", "", "b"]
  expect "abc".split("") == ["abc"]
)
```

A definition then reads top to bottom as its comment, which says what it
means, its signature, its clauses, and its examples, which show it used.

An example is an expectation and nothing more: it is checked whenever its
package is, asked by `faun test` with every other, and sees the module's
private definitions. What it adds is a name. A failing one says which
definition it is an example of, after the line `faun test` shows:

```text
error: this expectation is false
   --> std/str.fn:164:3
    |
164 |   expect "a,,b".split(",") == ["a", "b"]
    |   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |
    = note: it is an example of `Str.split`
    = note: left:  ["a", "", "b"]
    = note: right: ["a", "b"]
```

A method's examples are written in its type's block, beneath it, and are
named after the type. They are the module's expectations all the same,
read as though written after the block, so an example calls a method as a
caller does, `"a,b".split(",")`, and not as the block's own clauses may,
`split(text, ",")`. An `expect` in a block that no method stands directly
above is rejected: a block holds a type's methods and their examples, and a
test of the module as a whole is written outside it. An `expect` directly
beneath a block is an example of the type.

```ruby
# Twice `n`.
double : Nat -> Nat
double(n) -> n * 2
expect double(2) == 4
expect double(0) == 0

expect [1, 2].map(double) == [2, 4]
```

Here the first two are examples of `double`, and the third, after a blank
line, a test of the module.

The standard library's public methods each have examples, but
`hash_into`, which only a hasher calls, and a derived member written as a
signature alone, which has no clause to stand beneath.

Nothing reads examples yet but `faun test`: Faun has no documentation
generator and no language server. Either would show a definition as above,
its comment, signature and examples, and find the examples by the rule that
names them here.

## Rationale

### Why are imports absolute?

So a module has one name everywhere in its package. With imports relative
to the importing file, `main.fn` and `bots/random.fn` would name `throw`
differently, and moving a file would change the imports inside it. Read
from the root, moving a file changes only the imports that name it. The
cost is spelling the full path from the root, `sub.other`, even for a
sibling.

### Why no wildcard imports?

Every name a module uses is declared in it, named in one of its imports, or
the prelude's, so where a name comes from is found at the top of the file.
And since a name both imported and declared is rejected, a wildcard would
let a dependency break its importers by exporting something new whose name
an importer already declares. Naming each import costs a longer line;
`{boxed: make}` renames where two names would meet.

### Why must a module list its exports?

So that adding a definition never widens what other modules can depend on.
A helper is private until the export list says otherwise, and the list,
read in one line, is the module's whole interface. A type's constructors
are a second decision, `T` or `T.*`, because exposing a representation is
not the same as exposing a type: `Str` is exported with its methods and
without its wrapper, so other modules make text only through literals and
`Str`'s own methods, such as `from_utf8`. The cost is keeping the list in
step with the module, and writing a method for anything a caller needs
that a hidden constructor would have given it.

### Why does exporting a module make it public?

So that one list, the root's exports, is a package's whole public surface,
for names and modules alike, and the standard library follows the rule
every other package does. Rust declares modules and marks them `pub`, and
Python lists them in `__all__` without making the rest private; here the
module is imported, so its name has a source, and exported, so it is
public. A module's own exports are what its package may use, and the
root's exports are what other packages may, which gives the two levels of
visibility without a keyword for either. Public paths follow exports rather
than files, so a module the root does not export can move without breaking
anyone.

### Why are module names not namespaces?

So that a name has one spelling. With `combinatorics.permutations` beside
`import std.combinatorics {permutations}`, code would mix both and each
reader would decide which a file uses. Types already group what belongs to
them, `List.range` and `Map.empty`, so a module would mostly qualify what a
type already does. The cost falls on generic names two modules share, which
an import renames: `{product: power}`.

### Why is the prelude its own module?

So that what every program sees is chosen, not inferred. The root's exports
are the package's public API, and a type can be public without being in the
prelude: a program imports it from `std` instead. Adding a name to the
prelude is then one line in one file, and a deliberate one.

### Why does the prelude leave out the constructors of numbers and lists?

Because a program rarely needs `Zero`, `Succ`, `Pos`, `NegSucc`, `Nil` or
`Cons`, and may want the words for itself. Numbers and lists have a syntax
of their own, `0`, `5`, `[]` and `[x, *rest]`, which both builds and matches
them. With the constructors in the prelude, an unsigned `Err(Zero)` was an
error containing the number 0, and a tag named `Zero` needed a signature to
be one. Now it is a tag like any other:

```ruby
eval(0, _) -> Err(Zero)
eval(v, env) -> env.get(v).map_err(|_| Unbound)

expect eval(7, [1]) == Err(Unbound)
```

`True`, `Lt` and `Ok` have no other spelling, so `Bool`, `Order` and
`Result` keep their constructors in the prelude.

The cost falls on definitions that recurse on a number. `Succ(left)` matches
a positive number and binds the one below it. Without it, a clause for `0`
comes first and the next writes `left - 1`. A match on `Pos` and `NegSucc`
becomes a guard and `abs`. Where a constructor reads better, import it:
`import std {Succ}`. `import std {Nat}` instead allows `Nat.Succ` and leaves
the bare word free.

### Why no import cycles?

Each module is loaded after the modules it imports, so its imports'
interfaces are complete when its own names are resolved, and a program's
modules form layers that can be read from the bottom up. The recourse for
two modules that need each other is a third holding what they share. The
cost falls on types that refer to each other: they live in one module.
The standard library's types are one such vocabulary across files, `Bool`
returning `Str` and `Str` measured in `Nat`, and that works because every
module sees the prelude rather than importing it.

### Why a module for each type?

So that what a type is, everything it does and everything that can break it
are read in one file, and a change to one type touches one module and the
modules that use it. A module of several types grows in every direction at
once, and its imports and exports say less about what depends on what. A
small module also keeps its expectations beside the type they show, where a
reader looking for an example finds it. The cost is more files, and an
import line in each naming its neighbours; the root module keeps that from
reaching the library's users.

### Why `package {}` headers with path dependencies?

A package should mean the same wherever it sits. Its root's header holds
its whole dependency map, its imports are read from its own root, and its
inner modules are hidden from whoever depends on it, so a library can be
copied beside a program, or under it, without a line inside it changing.
The depending package names each dependency, so two libraries with one
name, or a library under a shorter name, need no change to either.

A path dependency is read as it is, with nothing fetched, hashed or
chosen. The cost is that a path's surroundings are part of the package:
moving a library moves the paths of everything that depends on it, which
is what a URL dependency is for.

### Why URLs named by hash, and Roc's versions?

A path dependency means the same wherever its package is copied, but only
on a computer that has the library at that path. A URL named by a hash
keeps the promise everywhere: the header names exact bytes, the cache holds
them by that name, and whatever server returns, what is read is what the
hash says. Roc has shipped this design, and following it borrows the
answers to common design questions: which bytes to hash, how a
shared cache survives two builds at once, how big a download may be, and
where a redirect may lead.

The bundle is made by `faun bundle`, not by a forge, because archives a
forge generates are not stable bytes: GitHub's changed compression in 2023
and broke every pinned hash of them. Hashing a file its author uploaded
makes hashing the bytes enough, and the hash is checked as the download
streams in. Faun's bundle needs no list of files, since a package is its
root and what that imports.

A lock file is needed where a manifest asks for a range, `^1.2`, and a
resolver searches for one version that satisfies every range, a problem
that is NP-complete in general and a SAT solver in practice. A URL names
one version, so there is nothing to search: the highest mentioned in each
compatible group is a rule anyone can apply by hand, and Go's minimal
version selection showed that such a rule is enough. Merging compatible
versions is what keeps one library's types one set of types across a
program; keeping every version apart would build both, with types that
cannot meet.

The cost is that versions are read by the compiler, not only by people,
and a library that breaks its interface in a minor release breaks the
packages that depend on it. `faun bump`, when it is built, is the check
against that.
Upgrading stays an edit to a header, which a tool can make by reading a
library's releases; the compiler never chooses a version newer than one
some header wrote.

Fetching runs nothing. A Faun package has no build script, so fetching one
is reading bytes, and a hash that matches says only that they are the bytes
the header's author chose, not that they are safe.

### Why a header of fields, with a language version?

A bundle never changes, so every header ever bundled must be read by every
later compiler: the header's shape is the one thing that cannot be changed
later. A record of named fields leaves room, and a field added later is
one a language version admits. The fields are few because Faun has no
registry and no build steps: a package's name is its importer's choice, its
version is in the URL, and what Cargo's features, profiles and build
scripts do is not Faun's to do.

The language version is what lets a frozen package outlive the language
changing under it. Without one, a name added to the prelude breaks every
package that declares its own, bundles nobody can edit among them, and an
old package on a new compiler fails with an error from deep inside it
rather than one saying which version it was written for. A missing version
means the running one, unlike Rust, where a missing edition is the oldest,
so a script never needs a header; `faun bundle` writing it is what keeps
the bundles, the only packages that cannot be fixed, from going without.
The cost is that every rule a version changes stays in the compiler for
the packages written before it.

`test_uses` is listed rather than inferred from what test code reaches,
though the compiler computes the same thing either way. Inferred, a test
helper called once from real code would become a dependency of every
package depending on this one, and with the highest mentioned version
chosen, its version mentions would change their builds, with nothing
saying so. Listed, that is an error, and changing what a package asks of
the packages depending on it is always an edit to its header.

Overriding a dependency deep in the graph, Cargo's `[patch]` or Go's
`replace`, is left out, both as a field and as a flag for one command. A
newer version is taken by mentioning it, since the highest mentioned is
used, and a fork is a vendored copy, with the packages between it and the
root vendored too. An override can come when a case needs it.

### Why are tests `expect`s in the module?

A test beside what it tests is read with it, kept in step with it, and
sees its private definitions, so nothing is exported only to be tested.
Since an expectation is a definition, a test that no longer type-checks is
an error under `faun check`, not a failure found later. And a test is only
a `Bool`, so no test framework, assertion library or runner protocol is
needed; the standard library holds 591 expectations, 555 of them examples,
and the examples directory about 780. What the compiler can settle while compiling it settles there, before
the program runs.

The cost: a failing expectation says which values made it fail only where
its last line is a comparison, and an expectation is pure, so a test of
effects is a program of its own. Property tests are a library, `examples/libraries/proptest`, whose
`forall` takes a generator, a property and a shrinker as callbacks.

### Why are examples expectations beside a definition?

So that what a definition's documentation shows is what holds. An example is
written once, in the language, where the definition is: it is type-checked
with the module, run by `faun test`, and fails beside what it shows when
the definition changes. There is one way to write a check, `expect`, and an
example is a check written in a place; the association is a rule about
where it stands, not a second syntax, so an editor, the grammar and the
formatter already read it, and the only tooling it needs is a lookup of
what stands above.

The cost is that whitespace means something: a blank line decides whether
an `expect` is an example or a test. It is the rule a comment documenting
the definition below it already follows by convention, and Go's for its
doc comments. Its recourse is that nothing changes but a name: an `expect`
on the wrong side of a blank line still runs, and its failure is only
labelled differently.

### Why not examples in comments, run by extracting them?

That is what most languages do. Rust's `` ``` `` blocks in `///`
comments are compiled and run by `cargo test --doc`, each as a crate of its
own; Elixir's `iex>` lines in `@doc` are run by `doctest Module` in an
ExUnit file, comparing what the shell would print; Python's `doctest`
compares the printed `repr` of `>>>` lines in docstrings. Each makes an
example code in a second language, the comment's, that an editor sees as
text, that the type checker reaches only once a tool extracts it, and that
a separate runner, `rustdoc --test`, ExUnit or `doctest`, asks. Rust and
Elixir check examples well, at the cost of that second pipeline and of
examples that type-check only when tested.

Languages without the pipeline show examples nothing checks. Gleam renders
`///` comments with `gleam docs`, and its examples are text; a community
tool, gleedoc, extracts them into tests. Roc's reference says a code block
in a doc comment is "for readers only. The compiler does not type-check
them or run them", and that an example to be checked should be written as a
top-level `expect` next to the function too: its builtins write
`## expect "z".repeat(3) == "zzz"` in comments, so an example is written
twice where it is checked at all. Faun has `expect` already, so the second
copy is the one to drop.

### Why not a block of examples belonging to the definition?

Pyret's functions may end in a `where:` block in place of `end`, holding
tests that run as a `check:` block does, named after the function: real
code attached to the definition by syntax, the closest design to this one.
In Faun it would be a new form beside `expect` holding nothing `expect`
cannot, and a definition is clauses, each a line, with nothing to end; a
`where:` would have to attach to the last clause, or the signature, and
`where` already introduces a signature's bounds. Adjacency gives the same
association with the form there is.

Go names the association instead: a function `ExampleSplit` in a test file
is an example of `Split`, run by `go test`, compared with its
`// Output:` comment, and shown by `go doc`. Naming the definition, as
`expect split: ...` might, would survive a blank line, but is a second
spelling of `expect` that must be kept in step with the name, and an
example's own call already says what it shows.

## History

- **2026-11-17:** a failed comparison came to say both its sides, a side
  with no `to_str` naming its type, and the test entry to print a record
  as each expectation is asked, so one that stops the program, or runs the
  test suite's interpreter out of steps, is named. Before, a failed
  expectation gave only its line, and running out of steps only
  `FuelExhausted`.
- **2026-11-22:** an `expect` directly beneath a definition became its
  example, allowed in a method block beneath a method, and named in what
  `faun test` says when it fails; the standard `Str` and `List` methods
  gained 138 examples, 17 of them tests from the end of `str.fn` and
  `list.fn` that read as illustrations, moved beneath what they show, and
  33 tests an example now shows were dropped. Before, a method block held
  only signatures and clauses, and a std definition's examples were prose
  in its comment, where it had any.

- **2026-11-27:** a library came to divide into small modules, each mainly
  carrying one type, behind a root module that exports its surface. Before,
  a library's modules grouped related types, a chess library's `square`
  module holding files, ranks, squares and directions.
- **2026-12-06:** the constructors of `Nat`, `Int` and `List` left the
  prelude, and are imported from `std`.

## Related

- [Methods](methods.md): what exporting a type exports of it
- [Tags](../values/tags.md): constructors, structural tags, and why a tag
  cannot forge a sealed type
- [Effects](effects.md): `std.host`, `main!` and the capabilities a program
  is passed
- [Functions](../values/functions.md): `expect` bodies are clauses of no
  parameters, as values are
- [Computation](../computation.md): what the compiler may settle before a
  program runs
