# Faun documentation

To learn the language, read [the tutorial](https://faun-lang.org/tutorial/).
[The specification](https://faun-lang.org/spec/) states its rules exactly.
Start with [the architecture](architecture.md) to work on the compiler. Each
topic has one note, which says what is true today and why. A change to a rule
of the language changes the specification too, which is in
[faun-lang.org](https://github.com/faun-lang/faun-lang.org/blob/main/content/spec.md).

| The language                           | Owns                                                    |
| -------------------------------------- | ------------------------------------------------------- |
| [Computation](language/computation.md) | what a program means: strict, pure, no loops, not total |
| [Types](language/types.md)             | inference, rows, `where` bounds, `[]`                   |
| [Data](language/data.md)               | tags, records and tuples                                |
| [Numbers](language/numbers.md)         | `Nat`, `Int`, the words, the floats                     |
| [Collections](language/collections.md) | `Str`, `List`, `Map`, `Set` and hashing                 |
| [Functions](language/functions.md)     | lambdas, callbacks, methods and operators               |
| [Patterns](language/patterns.md)       | patterns, conditions, blocks, coverage, binding         |
| [Modules](language/modules.md)         | imports, exports, packages, `expect`                    |
| [Effects](language/effects.md)         | `!`, `Host`, resources, `dbg`                           |
| [Host API](language/host.md)           | why each host contract has its shape, and what is next  |
| [Syntax](../src/syntax/README.md)      | commas, lines and what keeps the grammar small          |
| [Known warts](language/warts.md)       | what surprises, and has no good answer yet              |

| The compiler                          | Owns                                                  |
| ------------------------------------- | ----------------------------------------------------- |
| [Architecture](architecture.md)       | the whole repository, and where a pass belongs        |
| [Frontend](../src/frontend/README.md) | from source to Barb                                   |
| [Barb](../src/barb/README.md)         | the core language, its rules and its optimizer        |
| [Ranges](ranges.md)                   | how a number is proved small, and how floats run      |
| [Memory](memory.md)                   | layouts, reference counts, writing in place, the heap |
| [Targets](targets.md)                 | adding one, and what its Faun package holds           |
| [Optimizing](optimizing.md)           | choosing an optimization, and what has been tried     |
| [Diagnostics](diagnostics.md)         | how an error or a warning is worded                   |
| [Fuzzing](../src/fuzz/README.md)      | finding miscompiles                                   |

[STYLE.md](STYLE.md) says how Faun code and its documentation are written.

## What Faun leaves out

| Not in Faun                                    | Write instead                                      | Why                                                               |
| ---------------------------------------------- | -------------------------------------------------- | ----------------------------------------------------------------- |
| loops, `break`, `continue`                     | a function calling itself, a fold, a list's method | [computation](language/computation.md#why-no-loops)               |
| exceptions, panics, null                       | a `Result`, passed on with `?`                     | [data](language/data.md)                                          |
| mutation                                       | `x = f(x)`, its next value                         | [patterns](language/patterns.md#binding-again)                    |
| pointers, lifetimes, a tracing collector       | nothing: values are counted and reused             | [memory](memory.md)                                               |
| cyclic data                                    | indices or keys into a list or a `Map`             | [memory](memory.md#why)                                           |
| destructors                                    | `close!`, which the checker requires               | [effects](language/effects.md#resources)                          |
| ambient authority, global state                | the capability, passed as an argument              | [effects](language/effects.md#host-and-capabilities)              |
| function values, closures, currying            | a lambda passed to a call, or a sum with a `run`   | [functions](language/functions.md#why-are-functions-never-stored) |
| default, named and variadic arguments          | a record, a record update, a list                  | [functions](language/functions.md)                                |
| overloading, traits, inheritance               | a method of the type, a `where` bound              | [types](language/types.md#why)                                    |
| implicit conversions, subtyping                | a named conversion                                 | [style](STYLE.md#conversions)                                     |
| higher-kinded, higher-rank and dependent types | an `expect`, a `Result`, a private constructor     | [types](language/types.md#why-no-dependent-types)                 |
| macros, reflection                             | a derived member, or a program that writes source  | [functions](language/functions.md#derived-members)                |
| wildcard imports, import cycles                | the names, or a third module                       | [modules](language/modules.md)                                    |
| layouts, intrinsics, inline assembly           | nothing: the compiler chooses                      | [architecture](architecture.md#why-this-shape)                    |

Still undecided: calling C, concurrency
([effects](language/effects.md#open-questions)) and sizes in types
([types](language/types.md#why-no-dependent-types)).

## Keeping the notes

- Explain each topic in one note, and link to it from the others.
- Explain why a rule exists. The [grammar](../src/syntax/src/grammar.ebnf),
  the rejected programs in `src/cli/tests/refused/`, and the
  [standard library](../library) with its `expect`s say exactly what is
  accepted, and are tested. Where a note disagrees with them, it is wrong.
- Mention few names from the code and few measurements, because both go out of
  date. Keep a number if a decision was based on it.
- Describe Faun as it is today. Git has the history, and plans go under
  `## Open questions`.
- When you change a rule, give the reason, the cost and the alternatives you
  tried in its note.
- A fenced ` ```ruby ` block is run by `cargo test -p faun --test docs`.
  Mark a fragment ` ```ruby ignore `.
