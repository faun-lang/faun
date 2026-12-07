# Grammar audit

An audit of 2026-10-09 asked whether the grammar stays simple, unambiguous
and LL(1), with no edge case that a reader trips on. This is what it found
that still holds, checked against the compiler on 2026-12-07. The grammar
is `crates/syntax/src/grammar.ebnf`, and the rules on spacing are owned by
[syntax](forms/syntax.md).

## What holds

- **The grammar is LL(1).** A test checks that, that every rule is used,
  and that the grammar accepts and rejects what the parser does.
- **Space never chooses between two readings.** It decides only whether a
  spelling is valid. `f (x)`, `x .y`, `x -3`, `! x`, `[a, * rest]`, `a *b`
  and `a ==b` are each rejected with a message that says what to write.
- **Every construct puts a word between its head and its body:** `->` for
  a clause, `then` for a condition and for an arm, and `return` for a line
  that returns early.
- **A token with several readings is decided by its position or the next
  token,** never by context that the parser cannot see. `(` is a call where
  it touches an operand. `|` is a lambda's bar only where an argument
  begins, and alternatives in a test are parenthesized. `-` and `*` are
  prefixes only where they touch what they take.
- **A line beginning with `if` after a condition's result is the next
  condition.** A value is not finished before its `else`, and no pattern
  begins with `if`.

## What the grammar leaves to a later check

The grammar accepts each of these, and a check after parsing rejects it
with a message of its own:

- What only a pattern may contain, such as `_`, a range or `==name`, where
  a line is not a pattern.
- Arms anywhere but after `is`.
- A binding or a line that returns early as a tuple's member or an arm's
  pattern.
- An `is` tested again or compared, an `if` as an operand without
  parentheses, `expect` in a body, and a one-member tuple.

## Rationale

### Why does `|` keep three readings?

`|` is the `Bool` or, a pattern's alternatives and a lambda's bars. Each is
decided by position, but a reader learns three. Word operators, `and` and
`or`, would leave `|` to alternatives. They were declined because every
`Bool` expression would change. The cost is that alternatives in a test
need parentheses: `a is (True | False)`.

### Why does a line beginning with a ternary take no `else`?

`if a then b else c else return 0` parsed, with two `else`s that meant two
things. It is rejected, and the message says to write `(if a then b else c)
else return 0`. The grammar got smaller for it.

## History

- **2026-12-07:** conditions are written one way, so a guard no longer has
  a `->` and a value no `else if`
  ([pattern matching](forms/pattern-matching.md#conditions)).
- **2026-11-10:** loops were removed, and with them `do`, `continue` and
  `break` ([iteration](iteration.md)).
- **2026-10-13:** a line begins with the name it defines, so `(f) = 3` is
  rejected and the grammar's paired rules for a typed and an untyped
  operand were merged.
- **2026-10-10:** an arm is an expression and a clause, where it was a rule
  written twice.
- **2026-10-09:** a rest's `*` must touch what it takes. Before, `[a *b]`
  was read as `a * b`.

## Related

- [Syntax](forms/syntax.md): the grammar's goals, commas and spacing
- [Lints](lints.md): what is accepted but better written another way, such
  as `!!c` or `((x))`
