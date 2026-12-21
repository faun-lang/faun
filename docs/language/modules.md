# Modules and packages

Every file is a module.

## Imports

- **A path is read from the package's root,** its root module's folder:
  `import a.b {name}` is `a/b.fn` or `a/b/b.fn`.
- **An import names what it takes.** `{boxed: make}` renames, and `T.*`
  brings a type's constructors. There is no wildcard, since a dependency's
  new export could then clash with a name of yours.
- **`import combinatorics` alone** takes a module only to export it. A
  module's name is not a prefix: there is no `combinatorics.permutations`.
- **Imports form no cycle.** Types that refer to each other share a module.
- **The prelude needs no import.** It leaves out the constructors of `Nat`,
  `Int` and `List`, so their words are free for tags. The rest of the
  standard library is imported from `std`, and the target's host from
  `std.host`.

## Exports

`export { … }` is a module's whole interface. Nothing else is visible, and
there is no `pub`.

| A type is                  | Others can                             |
| -------------------------- | -------------------------------------- |
| an alias, `T = …`          | see straight through it                |
| exported as `T.*`          | build it, match it and read its fields |
| exported as `T`, so sealed | name it, and call its methods          |

- **What a module exports** its package may import. **What the root module
  exports** other packages may import, modules included.
- **Fields follow the constructor.** Outside its module, a sealed type is
  read through a getter ([style](../STYLE.md#the-shape-of-a-library)).
- **Methods have no visibility.** Whoever has a value can call them.
- **A sealed type cannot be forged,** so its module can promise something
  about every value, as `Str` promises valid UTF-8.

## Expectations

`expect` and a `Bool` is a test, in the module it tests, so it sees private
definitions. It is type-checked with the module, and `faun test PATH` runs
those of the whole package. Where it ends in a comparison, a failure shows
both sides. It is pure: a test of effects is a program.

**An `expect` directly beneath a definition is its example.** `faun docs`
shows it with the comment directly above the definition. A blank line makes
it only a test, and so does having no method above it in a type's block.

## Packages

A package is its root module and what that imports. The root may begin with
a header:

```ruby ignore
package {
  uses: {
    flate: "../../flate/src/flate",
    json: "https://example.org/json-1.2.0-HASH.tar.zst"
  },
  test_uses: { proptest: "../../proptest/src/proptest" },
  faun: "0.1"
}
```

- **A dependency is a path or a URL,** and the name for it is yours. Only its
  root's exports can be imported.
- **`test_uses`** is for expectations. Real code that reaches one is
  rejected, and a dependency's own `test_uses` never affect yours.
- **`faun`** is the language version it is written for. A newer one than the
  compiler's is rejected. No change to the language has needed it yet.
- A script needs no header.

**A URL names exact bytes.** `faun bundle` writes a package as a file named
by the BLAKE3 hash of its contents, and the compiler rejects a download that
does not match. Fetching runs nothing. Bundles are cached and shared, and
`faun fetch PATH` downloads all of a package's dependencies and prints their
tree.

**Versions are chosen without a solver or a lock file.** A URL may contain
`MAJOR.MINOR.PATCH`. Of the versions that share a major, or a minor below
`1.0.0`, the build uses the highest that any header names. Different majors
are different packages. If a dependency needs a higher version than your own
header names, that is an error that shows the chain. So an upgrade is always
an edit to a header. There is no override: to use a fork, copy it in.

## Open questions

- A warning for a `uses` that only tests reach.
- A command that compares a package's interface with its last release's and
  says which number to raise.
