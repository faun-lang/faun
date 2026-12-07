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
the code itself, such as `_`.

Warnings are shown only when there are no errors, and only for the
package's own modules, because a reader cannot fix a dependency. The first
twenty are shown. `check`, `build`, `run` and `test` take `--deny-warnings`,
which fails after showing them, for a build that checks finished code.

Built:

- **An unused binding,** a name a line binds with `=` and nothing reads. It
  catches a typo that binds a new name, `totl = total + 1`, and a name bound
  again in a branch, whose value is lost when the branch ends. A name
  starting with `_` is exempt. So are parameters and the names in a test
  or an arm, which say what a shape contains.
- **An ignored `Result`,** a line that is an effect's call alone, such as
  `file.close!()`, where the error would go unseen. `?` passes the error on,
  and `_ = file.close!()` discards it. Exempt are `print!`, `println!` and
  `print_lines!`, which every small program calls, and `dbg`. In a generic
  definition, such as one without a signature, only a caller may decide
  that a line is a `Result`. One that nothing calls then gets no warning. See
  [effects](forms/effects.md#why-not-refuse-an-effects-answer-dropped-on-a-line-of-its-own).
- **An unused import,** a name that the module neither uses nor exports. An
  import that only inference needs, to decide whose method an unknown value
  has, is used. So is `import checks` for a module of the same package,
  because the import is what runs its expectations.
- **An unused definition,** a function or constant that no export, `main!`,
  method or expectation reaches. Functions that only call each other are
  unused. A leading `_` keeps one, with everything it uses. A package with
  neither exports nor `main!` gets none of these, because it is still being
  written.
- **`x = x`,** a line that binds a name to itself.
- **A `dbg` left in,** in a build without `--debug`, where it writes nothing.
  With `--debug` it is doing its job. See [debugging](forms/debugging.md).
- **A test that is always true,** `n is _`, or `pair is (a, b)`, which a
  binding says more plainly: `(a, b) = pair`.
- **An expectation that says nothing,** one that is always `True`, as `… |
  True` is, or that compares a value with itself, `f(x) == f(x)`. Both sides
  must be written alike. To test equality itself, call it by name:
  `F64.nan.equals(F64.nan)`.

Not built:

- **A file name some host cannot create,** `CON`, `aux.txt`, a trailing
  dot, on every host. See [files](effects/README.md#files).

## Lints: forms with a plainer spelling

- **`x is 3`,** written `x == 3`.
- **A two-arm `is` ending in `_`,** written as an `if`.
- **An `else` line before a block's last line,** where the rest is one
  value, written as a ternary.
- **A many-way `is` on a bare parameter,** written as clauses.
- **A walk that is a method already,** a recursion over a list that is
  `sum`, `map`, `find`, `count`, `fold` or `fold_until`.
- **A conversion where a numeral would do,** `Int.of_nat(3)` where the
  type is known, written `3`.
- **Redundant parentheses,** and a doubled prefix, `!!c` or `--x`.
- **Neighbouring clauses with the same head,** written as one whose
  conditions share it. See
  [conditions](forms/pattern-matching.md#conditions).
- **Clauses alike but for the constructor they match,** written as one
  clause of an or-pattern: `outcome(Won(fight)) -> [fight]` and
  `outcome(Going(fight)) -> [fight]` are `outcome(Won(fight) |
  Going(fight)) -> [fight]`.
- **A lambda that only reads a chain from its parameter,** `|gear|
  gear.cost`, written as a section, `.cost`. See
  [functions](values/functions.md#sections).
- **A lambda that only applies `+`, `-`, `*`, `/`, `%`, `==` or `!=` to its
  parameter,** `|v| v + 1` or `|x| x == k`, written as the operator's
  method in a section, `.add(1)` or `.equals(k)`. A comparison stays a
  lambda: `.cmp(k).ge()` reads worse than `|x| x >= k`.
- **`map_err(|_| Missing)`,** written `err_as(Missing)`.
- **`fold(0, |total, x| total + x)`,** written `sum()`.
- **`xs.len() == 0`,** written `xs.is_empty()`.
- **`b == True` and `b == False`,** written `b` and `!b`.
- **A power reduced by hand,** square-and-multiply taking a remainder at
  each step, written `base.pow(exponent) % modulus`, which the compiler
  reduces at each step. See [numbers](values/numbers.md).
- **A record copied into a tuple and back only to be ordered,** written
  as an order by a key, `sort_on(|r| (r.spent, r.boss))`, or a sorted map
  keyed by the one field that orders it.

## Lints: style

- **Recursion nesting,** walks inside walks past a depth that a style
  chooses.
  The compiler rejects no depth.
- **A number standing for no limit,** `2.pow(64)` or `999999`, written as
  a tag that says so, `[Forever, After(Nat)]`.
