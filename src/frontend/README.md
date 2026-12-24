# The frontend

Reads a package, reports every error a programmer can cause, and lowers an
application to [Barb](../barb/README.md): typed, first-order, one copy of
each definition per type and callback. Below here a program is rejected only
for what its target cannot do.

A package whose entry defines `main!` is an application. Any other is a
library, which is checked and never becomes Barb. The frontend knows a
target only as a `Platform`: its host module, and which routines it has and
which of them consume their arguments.

## The stages

| Stage                 | What it does                                                                 |
| --------------------- | ---------------------------------------------------------------------------- |
| `load_program`        | parses each module as imports lead to it, and links them                     |
| `resolve`             | gives names their identities, expands aliases, desugars                      |
| `checked`             | infers types, and checks that patterns cover their values                    |
| `analyze_package`     | the stages so far, with the host. The linter stops here                      |
| `check_package_using` | specializes calls, lowers callbacks, checks resources, compiles patterns     |
| `barb_lower`          | discovers the types and helpers needed, declares them all, then defines them |

- **Specialization** starts from the entry, or from every callable
  definition of a library. A request keeps its caller, so an error in a
  dependency points back to the package.
- **Callbacks** become the values they capture and a direct call. The
  resource checker runs after this, on concrete calls.
- **Paths that continue with the same work** share a function, a join. An arm
  that several paths select is copied into each while the copies stay small.
- **Expectations** become a `main!` that prints which are true. To explain
  the false ones, `observe` rewrites their checked definitions to record each
  value, that program runs too, and `diagram` draws what it printed.

## What is blessed

A literal becomes a value of a standard type, and an operator or other sugar
becomes a call of a standard method. That choice is all a blessing makes. It
never says what a function means or makes one fast. One module resolves all
the blessed names, and the rest of the frontend uses its symbols, never a
spelling.

A numeral at an `Int` or a word is what that type's `from_nat` returns, so
`from_nat` is lowered to Barb and evaluated while the numeral is compiled.
