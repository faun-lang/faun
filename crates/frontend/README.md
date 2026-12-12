# faun

The Faun frontend: it reads a package, checks it, and lowers an
application to [Barb](../barb/README.md).

Every error a programmer can cause is found here. What comes out is plain
Barb: typed, monomorphized, first-order, with no syntax sugar left. Below
the frontend, a program is only rejected for what its target cannot do.

## Applications and libraries

A package whose entry defines `main!` is an application. One that doesn't
is a library, and the frontend's checks are all a library has: it never
becomes Barb. The target matters to the frontend only through its host
module, which says what `Host` offers, and the routines it provides:
which there are, and which consume their arguments. A `Platform` says
exactly that much, and nothing about words, classes or images.

The frontend depends on `faun-barb` alone. What becomes of its Barb --
optimization, machine IR, a target's image -- is `faun-driver`'s to
sequence, and `faun_driver::platform` reads a `Platform` off a target.

## Where tools can stop

- `load_program` reads and parses each module as imports lead to it, then
  links the module graph. A syntax tool can inspect the trees here.
- `resolve` gives names their identities, expands aliases and rewrites
  record builders. `checked` takes that program and its context through
  type inference and pattern coverage.
- `analyze_package` runs the package path through the same point. It
  includes the host signature for `main!`, checks uses of test code and
  returns the typed definitions, source context and warnings so far.
  A linter can still see generic functions that nobody calls.
- `check_package_using` continues through specialization, callback
  lowering, resource checks and pattern compilation. This is where
  warnings about ignored results become available. Only applications
  go on to Barb.

## What it checks

Names, types, the coverage of clauses and arms, that functions stay second
class, that each resource is consumed exactly once, effects, and that
`main!` and the host meet the application's ABI. The
[notes](../../docs/README.md) own the rules. What the syntax itself must
keep is listed under [grammar invariants](../syntax/README.md#grammar-invariants).

## From typed definitions to pattern decisions

1. **Specialize calls.** Start with the entry point, then process each
   independently callable definition in the package. A concrete call
   discovered while building a body adds work only once. Keep the
   caller for each request so an error in a dependency can point back
   to the package.
2. **Lower callbacks.** Find the values each lambda captures. Replace
   callback parameters with those values and emit a direct call for
   each combination of callbacks. The resource checker can now follow
   the concrete calls.
3. **Compile patterns.** Normalize tests and bindings, then decide which
   pattern to test first. A guard can fail and a branch can return
   early. When several paths continue with the same work, put that
   work in a shared function called a join.

## What it lowers to Barb

- Every definition at concrete types: monomorphized.
- No function values: each set of callbacks gets its own specialized definition.
- Every call and construction saturated, every match covering its type.
- Exactly one entry, `main!`'s.
- Nothing about what a function means. Barb recognizes that from the code.

## How a program becomes Barb

1. **Discover** the concrete types and helper functions that the pattern
   decisions need. Follow constructor fields to find types that only
   appear inside other types.
2. **Declare** the types, constructors and functions in Barb. Assigning
   IDs before emitting bodies lets recursive calls refer to each other.
3. **Define** the bodies using those IDs. Each match binds its own
   values while retaining access to locals from the enclosing body.

The same passes compile an individual definition when the frontend
needs to evaluate a numeric conversion at compile time.

## What's blessed

Some syntax must become something, and the language says what: a literal
becomes a value of a standard type, and an operator or other sugar becomes
a call of a standard method. A blessing chooses that target and nothing
more. It never says what a function means or makes one fast. All blessed
names are resolved in one module, and the rest of the frontend uses the
symbols it resolves, never a spelling.

One blessing is more than a rewrite. A numeral at an `Int` or a word is
the value its type's `from_nat` returns, and it is rejected where
`from_nat` returns an error. That result must be known where the numeral
is compiled, so `from_nat` is lowered to Barb and evaluated there, by the
evaluator Barb folds constants with. The blessing still says nothing of
what `from_nat` means, which is whatever its code returns.

The notes own the rules themselves: [numbers](../../docs/language/values/numbers.md)
for numerals, [operators](../../docs/language/forms/operators.md) for operators,
and [methods](../../docs/language/forms/methods.md) for the members a type gets
without declaring them.
