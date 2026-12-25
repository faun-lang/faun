# Modules and packages

Every file is a module.

## Imports

- A path is read from the package's root, which is its root module's folder:
  `import a.b {name}` is `a/b.fn` or `a/b/b.fn`.
- An import names what it takes. `{boxed: make}` renames, and `T.*`
  brings a type's constructors. There is no wildcard, since a dependency's
  new export could then clash with a name of yours.
- A new name keeps the old one's `!` and the case of its first letter, so a
  call still shows an effect: `{print!: log!}`.
- An `import` or an `export` lists each thing once. Write `.*` only after a type
  with constructors to give. An alias, a value and a sealed type have none.
- `import combinatorics` alone takes a module only to export it. A
  module's name is not a prefix: there is no `combinatorics.permutations`.
- Imports form no cycle. Types that refer to each other share a module.
- The prelude needs no import. It leaves out the constructors of `Nat`,
  `Int` and `List`, so their words are free for tags. The rest of the
  standard library is imported from `faun`, and the target's host from
  `faun.host`.

## Exports

`export { … }` lists everything that other modules can import. There is no
`pub`.

| A type is                  | Others can                             |
| -------------------------- | -------------------------------------- |
| an alias, `T = …`          | see straight through it                |
| exported as `T.*`          | build it, match it and read its fields |
| exported as `T`, so sealed | name it, and call its methods          |

- The package's other modules may import what a module exports. Other packages
  may import only what the root module exports, which can include modules.
- Fields follow the constructor. Outside its module, a sealed type is
  read through a getter ([style](../STYLE.md#the-shape-of-a-library)).
- Methods have no visibility of their own. Code that has a value can call them.
- Only a sealed type's own module can build one, so the module can promise
  something about every value, as `Str` promises valid UTF-8.

## Expectations

`expect` and a `Bool` is a test. It is written in the module it tests, so it
sees private definitions. It is type-checked with the module, and
`faun test PATH` runs those of the whole package. With `--only=sub/m.fn` it runs
one module's, and with `--only=sub/m.fn:3` the one on that line, in the form
that a failure prints. An `expect` is pure, so testing an effect takes a
program.

A failure shows each value beneath the code it came from, and which code
did not run:

```text
expect find(nums, 7).is_ok() & nums.size() > 5
       |    |        |       | ~~~~~~~~~~~~~~~
       |    |        False   | (not evaluated)
       |    [3, 1, 2]        False
       Error(Missing)
```

Because an `expect` is pure, a false one is evaluated a second time to find
these values, and one that passes costs nothing more. A value whose type has no
`inspect` is left out. Below two long sides of an `==` are the parts that
differ, matching the elements of lists, the keys of maps and the members of
sets:

```text
left → right
[0]:     {age: 30, name: "Ann"} (only on the left)
[2].age: 52 → 53
```

The parts are those that `inspect` writes. If it writes none, both sides
are shown from where they differ.

An `expect` directly beneath a definition is its example. Further
`expect` lines belong to the same definition until a blank line or a new
definition. A comment alone does not end the examples. `faun docs` shows
the examples of public definitions. `faun test` runs the examples and
the tests after the blank line.

## Packages

A package is its root module and what that imports. The root may have one
header, above every other line but a comment:

```ruby ignore
package {
  uses: {
    regex: "../../regex/src/regex",
    json: "https://example.org/json/1.2.0/HASH.tar.zst"
  },
  faun: "0.1"
}
```

- Under `uses`, a dependency is a path or a URL. A path starts from the header's
  folder and, like an import, leaves out the `.fn`. `"../json"` is `../json.fn`
  or `../json/json.fn`. You choose the name for either, except that `faun` is
  the standard library's. Only the root's exports can be imported. An import
  that also names a module of your own is an error.
- `faun` is the language version the package is written for. A newer one than
  the compiler's is rejected. No change to the language has needed it yet.
- A script needs no header.

A URL names exact bytes. `faun bundle` writes a package as
`HASH.tar.zst`, named by the BLAKE3 hash of its contents. The URL begins
with `https://` and ends in that name, and the compiler rejects a download that
does not match. A bundled package can depend only on URLs, not on paths. Every
command downloads the bundles it needs, and downloading runs none of their code.
Bundles are cached and shared.

Choosing versions needs no solver and no lock file. A URL may contain
`MAJOR.MINOR.PATCH`. Of the versions that share a major, or a minor below
`1.0.0`, the build uses the highest that any header names. Different majors
are different packages. If a dependency needs a higher version than your own
header names, you get an error that shows the chain. So an upgrade is always
an edit to a header. There is no override: to use a fork, copy it in.

## Open questions

- A warning for a `uses` that only tests reach.
- A command that compares a package's interface with its last release's and
  says which number to raise. The interface includes what no signature shows:
  [which resources a function takes](effects.md#resources).
