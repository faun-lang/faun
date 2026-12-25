# The frontend

The frontend reads a package, reports the errors in its code, and lowers an
application to [Barb](../barb/README.md), which is typed and first-order. Barb
has a separate copy of each definition for each combination of types and
callbacks it is used with. The later stages reject a program only if its
target can't run it, for example because the image is too large.

A package whose entry defines `main!` is an application. Any other package is
a library, which the frontend checks but doesn't lower to Barb. The frontend
knows little about a target. A `Platform` has the target's name, which leads
to its host module, and the length of the longest list it can store. The
routines are the definitions without a body in the target's package.

## The stages

| Stage                 | What it does                                                                 |
| --------------------- | ---------------------------------------------------------------------------- |
| `load_program`        | parses each module as imports lead to it, and links them                     |
| `resolve`             | gives names their identities, expands aliases, desugars                      |
| `checked`             | infers types, and checks that patterns cover their values                    |
| `analyze_package`     | the stages so far, with the host. The linter stops here                      |
| `check_package_using` | specializes calls, lowers callbacks, checks resources, compiles patterns     |
| `barb_lower`          | discovers the types and helpers needed, declares them all, then defines them |

Specialization starts from the entry and from each definition of the package
that can be checked without a caller, even if the entry never reaches it. Each
request for a copy records its caller, so an error in a dependency can point
back to the package.

A function that takes a callback becomes a copy that calls the lambda
directly, and takes the values the lambda captures as arguments. The resource
checker runs after this, when every call names its function.

When several paths select the same arm, the arm is copied into each of them.
If the copies would be too large, the paths call one shared function instead,
which the code calls a join.

For `faun test`, the frontend generates a `main!` that evaluates the
expectations and prints the results. If some are false, `observe` rewrites
them to record the value of each part. The rewritten program runs too, and
`diagram` draws its output under the source.

## What is blessed

A blessed name is a standard definition that Faun's syntax refers to. A
literal becomes a value of a standard type, and an operator or other sugar
becomes a call of a standard method. The frontend knows only which definition
to use. It passes on nothing about what the definition computes, and Barb
[recognizes](../barb/README.md#recognized-not-blessed) that from the code.
`blessed.rs` looks up all the blessed names, and the rest of the frontend
uses the symbols that it finds.

The value of a numeral at `Int` or a word type is whatever the type's
`from_nat` returns for it. To compile the numeral, the frontend lowers
`from_nat` to Barb and evaluates it.
