# Syntax

This note owns the grammar's goals and the comma rule. The
[grammar](../../../crates/syntax/src/grammar.ebnf) states the exact rules.

## Goals

- No symbol table is needed to parse.
- Layout and indentation mean nothing.
- The grammar is LL(1), for a small deterministic parser, incremental
  parsing, error recovery and better error messages.
- Few keywords.

The syntax crate's README lists these as
[grammar invariants](../../../crates/syntax/README.md#grammar-invariants), each
with the test that guards it.

## Commas

Peers are separated by commas in every sequence written between delimiters:
arguments and clause-head patterns, lambda parameters, tuples, lists,
records and their patterns, type arguments, function, tuple and record
types, tag rows, and the names of `import`, `export` and `package`.

- A sequence may end with a comma, a rest's included: `[h, *t,]`. A
  `where` list's bounds are joined by `&`, not parted by commas
  ([types](../types.md#why-are-bounds-joined-by-)).
- A function type's parameters are parenthesized, as a clause head's are:
  `add : (Nat, Nat) -> Nat`. One parameter may go bare, `fib : Nat -> Nat`,
  and a tuple-typed parameter keeps its own parentheses,
  `((Nat, Nat)) -> Nat`.
- A tuple has at least two members: `(a)` groups, and `(a,)` is an error.
- Method blocks `.( … )`, bindings, method chains, operators and string
  splices take no commas.

Space means nothing but inside a string. `[a -b]` is `[a - b]`, `f (x)` is
`f(x)`, `x .y` is `x.y` and `r ?` is `r?`, so how a program is spaced is a
matter of style alone.

A line goes on with the next, unless the next begins with `(`. No token
marks a line's end: two operands never stand side by side, so a line ends
where what follows cannot go on with it, and a name, a literal or a
keyword beginning a line begins the next. A long condition breaks before
or after its `&`:

```ruby
within : (Nat, Nat) -> Bool
within(total, limit) -> total > 0 &
  total < limit

expect within(3, 5)
```

A line beginning with an operator goes on with the one above, so a block's
line that negates its value is written `(-x)`. A `(` beginning a line
opens no call, so a block's line `(a, b) = pair` is its own. Lines are
written one to a line: two definitions on one line are rejected.

A token with several readings is decided by its position or the next
token. `(` after an operand is a call's, and a group's elsewhere. A `-`,
`*` or `==` after an operand is infix, and elsewhere a negation, a rest or
a pattern's comparison. `|` is a lambda's bar
only where an argument begins. Every construct puts a word between its
head and its body: `->` for a clause, `then` for a condition and for an
arm, and `return` for a line that returns early.

The grammar accepts a few things that a check after parsing rejects, each
with a message of its own:

- What only a pattern may contain, such as `_`, a range or `==name`, where
  a line is not a pattern.
- Arms anywhere but after `is`.
- A binding or a line that returns early as a tuple's member or an arm's
  pattern.
- An `is` tested again or compared, and a one-member tuple.
- A line's head that does not fit the line, such as `f(x) = …`.

## Rationale

### Why commas?

They are what every reader expects, so the syntax spends none of its
strangeness on separators. Whitespace-separated arguments are the first
thing a reader notices, and every discussion of the language would begin
there and not with effects or in-place reuse. Roc moved from whitespace
application to `f(a, b)` for much the same reason.

The gains:

- **Compound arguments.** Without commas the reader has to know precedence
  to count arguments. About 2–3% of lines have such an argument, and they
  are the lines that are hard to read: `lower(r * 10 s mp * 10 mm * 10 k -
  1 closed fuel digits)` has eight.
- **Records.** `{x: n y: n.add(n)}` scans as `x: (n y): …` until the eye
  finds the colons.
- **Editors.** Argument text objects and `f,` jumping split on commas, and
  work without a tree-sitter grammar.
- **Diagnostics.** Without commas, `f(a + b)` missing its `+` is `f(a b)`,
  two arguments, and the mistake is reported as an arity or type error.
  With commas it is an error at the gap, and a comma is a place to resume
  after an error in a long list.
- **Pasted and generated code.** Readers of C, Rust, Python and JSON see
  `f(a b)` as a missing comma, and so do language models trained on them.

### What do commas cost?

Length, mostly in the long lines. A heuristic tokenizer counted peer
boundaries over the Ori corpus (151 files, 7,698 code lines) and Faun's
`.fn` files (41 files, 2,731 code lines) as they were in September 2026,
±5%. Mean line length rose about 3%, and 4.5% on clause lines, but a third
more Ori lines crossed 80 columns and twice as many Faun lines crossed 100:

|                        | Ori before | Ori after | Faun before | Faun after |
| ---------------------- | ---------: | --------: | ----------: | ---------: |
| Mean line length       |       40.1 |      41.3 |        39.1 |       40.6 |
| Lines changed          |          — |       53% |           — |        58% |
| Lines over 80 columns  |        315 |       417 |         145 |        183 |
| Lines over 100 columns |         57 |        78 |          18 |         37 |

Clause heads and signatures take 43% of the commas in Ori and 59% in Faun,
so pattern-matching code pays the most, and a group of clauses loses the
look of a table: `step(digit _ _ _ _ _ _ True False)` becomes `step(digit,
_, _, _, _, _, _, True, False)`.

Short, plain elements (names, `_`, literals, small patterns) read better
without commas. Anything with an operator, a colon or a nested call reads
better with them. One separator rule for all of them was judged worth the
loss in the first kind.

### Why can spacing not change meaning?

With whitespace as the separator, spacing had to decide what `-`, `*` and
`|` were: `[h *t]` spread and `h * t` multiplied, `f(a |x| x)` opened a
lambda and `a | b` was an or. Those rules existed for about one line in
200, yet a formatter or generator that changed spacing could change what a
program meant.

With commas the token before an operator says what it is: after an operand
it is infix, and after `,` or an opening bracket it is a prefix, a rest or
a lambda. A tree-sitter grammar needs no spacing-sensitive tokens.

Until 2026-12-20 spacing was still checked where it might mislead: `x -3`,
`a *b`, `f (x)` and `x .y` were rejected. Each check was one more rule for
a reader to learn and for the lexer to keep, and a generated program
tripped on them. The cost of dropping them is a missing comma: `[a -b]` is
one subtraction, not two members, and is reported, if at all, as a type's
mistake rather than a comma's.

### Why may every sequence end with a comma?

So a list written one element per line changes one line when an element is
added or moved. The other policies:

- **Forbidding it,** as Haskell and JSON do, costs two-line diffs and
  drives programmers to leading commas.
- **Requiring it on multi-line sequences,** as Go does, exists for
  semicolon insertion, which Faun lacks.
- **A newline as a comma,** as in F#, puts layout back in the grammar and
  makes `f(a\n- b)` ambiguous again.

Allowing it everywhere is one rule. A formatter writes one exactly when the
closing bracket is on its own line.

The cost is spellings nobody writes, such as `|a, b,|`, and two spellings
of every one-line sequence until a formatter picks one.

### Why does a signature parenthesize its parameters?

`add : (Nat, Nat) -> Nat` reads as the clause head `add(a, b)` below it,
as the function types of Rust and TypeScript do, and means the same in a
signature as in a parameter. The other spelling, `add : Nat, Nat -> Nat`,
makes a function-typed parameter `(a, b -> c)`, which looks like a tuple of
`a` and `b -> c`.

The cost is two characters in a multi-parameter signature, and doubled
parentheses for a tuple-typed parameter, `((Nat, Nat)) -> Nat`, as in Rust.

### Why does a line go on unless the next begins with `(`?

Until 2026-12-20 the lexer marked a line's end with a token, between a
token that could end a line and one that could begin one, outside every
bracket but a block's. A line beginning `if` was the exception, joined to
the line above where it continued a guard or a choice, which cost the
lexer a stack of brackets and a bit for each. A line beginning with an
operator was rejected, so a long expression broke only after one.

Since operands never stand side by side, the parser finds a line's end
without the token: it is where the next token cannot go on. One case is
left, a `(` that could call the line above or begin the next, and a `(`
beginning a line always begins the next: it is a tuple's or a block's far
more often than a call split from its function. So the lexer decides
three things from context, and a line beginning `if` joins a guard or a
choice because the parser is still reading one. An expression breaks
before an operator as well as after.

The cost is a line beginning with a prefix. A block's line `-x` subtracts
from the line above, and is written `(-x)`; an arm whose pattern begins
`-` or `==` likewise. A list element split across lines, `[f\n(x)]`, is
two elements missing a comma.

### Why is `(a,)` an error?

In Python `(a,)` is a tuple and `(a)` is not, a well-known trap. Faun's
tuples have two or more members, so a one-member tuple has no use, and
`(a,)` is rejected rather than read as either a tuple or a grouping.

### Why not optional commas?

Clojure treats commas as whitespace, which would let clause tables stay
bare. But wherever a comma is left out, space would decide again whether
`[a -b]` holds one member or two, and a formatter must choose a house style
anyway. The parsing and tooling gains depend on commas being
required.

### Why not whitespace with parenthesized compound elements?

Peers could stay space-separated, with an element containing an infix
operator parenthesized in a sequence of two or more: `gcd(b (a % b))`. This
is Haskell's rule for application carried into argument lists. It changes
only 3–5% of lines (mean 40.2 columns in Ori, 324 lines over 80) and fixes
compound arguments. But records still read as `x: (n y): …`, and spacing
matters more: `f(a (b + 1))` and `f(a(b + 1))` are two arguments against
one nested call, distinguished by a space. The syntax is as unusual as
whitespace, with a rule to learn.

### Why not Haskell's split?

Haskell uses juxtaposition where the form is application (calls, clause
patterns, type application) and commas where it is data (tuples, lists,
records, imports), and pays with parentheses around compound arguments and
`$` to avoid them. A Faun shaped that way, commas in data and parenthesized
compound elements in calls and clause heads, changed 17% of Ori lines and
kept heads and signatures bare, where commas cost most. It was rejected for
its two separator rules: `f(a b)` beside `(a, b)`.

### Why does `|` keep three readings?

`|` is the `Bool` or, a pattern's alternatives and a lambda's bars. Each is
decided by position, but a reader learns three. Word operators, `and` and
`or`, would leave `|` to alternatives. They were declined because every
`Bool` expression would change. The cost is that alternatives in a test
need parentheses: `a is (True | False)`.

### Why does a line beginning with a ternary take no `else`?

`if a then b else c else return 0` parsed, with two `else`s that meant two
things. It is rejected, and the message says to write `(if a then b else c)
else return 0`.

## History

- **2026-09-26:** commas replaced the whitespace-separated syntax taken
  from Ori, `f(a b)` and `add : Nat Nat -> Nat`, in which spacing decided
  what `-`, `*` and `|` were.
- **2026-10-09:** a prefix `-` or `!` and a rest's `*` must touch what they
  take, and an infix operator is spaced alike on both sides.
- **2026-12-17:** only an infix operator at a line's end carries the line
  on. Before, a line beginning with one also continued the line above, and
  a line beginning `- x` continued it where one beginning `-x` did not.
- **2026-12-20:** a `where` list's bounds came to be joined by `&`, so
  every comma sequence may end with a comma.
- **2026-12-20:** a line came to go on with the next unless that begins
  with `(`, and no token marks a line's end. Before, a line beginning with
  an operator was rejected, and a line break ended a line between a token
  that could end one and one that could begin one.
- **2026-12-20:** space came to mean nothing. `f (x)`, `[a -b]`, `! x`,
  `x .y` and `r ?` read as they do written tightly; before, each was
  rejected.

## Related

- [Tuples](../values/tuples.md): two members or more
- [Types](../types.md): signatures and `where` bounds
- [Pattern matching](pattern-matching.md): clause heads
