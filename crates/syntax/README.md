# Syntax

The lexer, the parser, and the tree they read a source into. This note also
owns the rules of the syntax that a reader meets, and why. The exact rules
are the [grammar](src/grammar.ebnf).

The goals: a file parses alone, with no symbol table and one token of
look-ahead; layout means nothing; few keywords.

## For a reader

- **Peers are separated by commas** everywhere, and any sequence may end
  with one, so a list written a line per element changes one line when it
  grows. A `where` list's last constraint is the exception.
- **A call's `(` touches what it calls.** `f (x)` is rejected.
- **`(a)` groups.** A tuple has two members or more, and `(a,)` is rejected.
- **A function type's parameters are parenthesized,** as a clause's are:
  `add : (Nat, Nat) -> Nat`. One may go bare, `Nat -> Nat`.
- **Space never chooses between two readings.** A prefix `-` or `!` and a
  rest's `*` touch what they take, and an infix operator is spaced alike on
  both sides. `x -3`, `a *b` and `[a -b]` are rejected.
- **A line continues past an infix operator at its end,** never past one
  that begins the next line:

```ruby
within : (Nat, Nat) -> Bool
within(total, limit) -> total > 0 &
  total < limit

expect within(3, 5)
```

**Why commas?** Every reader expects them, an argument such as `r * 10`
needs no parentheses, and a missing operator is an error at the gap. The
syntax had none until September 2026, and then spacing decided what `-`, `*`
and `|` meant. The cost is about 3% longer lines, most of it in clause
heads.

**Why does `|` have three readings?** It is the `Bool` or, a pattern's
alternatives and a lambda's bars, each decided by position. Words for the
first, `and` and `or`, would change every condition. So alternatives after
`is` take parentheses: `x is (A | B)`.

## For a tool

The tree is the source as written: lines in order, parentheses and sections
as nodes, and a byte span on every node. Nothing is desugared. `parse`
requires a valid module. `parse_file` keeps the tokens, the comments and the
errors beside the tree, for a file still being written:

```rust
let file = faun_syntax::parse_file("id(x) -> x  # identity\n").unwrap();
assert!(file.errors.is_empty());
for span in file.comments() {
    assert_eq!(span.text(file.source()), "# identity");
}
```

## Grammar invariants

Properties to keep, or to give up on purpose: change the line here and the
number in its test together. The tests are in `src/ebnf.rs` and `src/lex.rs`.

- **The grammar is LL(1) over tokens.** A second token is read only to word
  an error. (`grammar_is_ll1_and_fully_used`)
- **The lexer decides eight things from context,** listed in `Context`,
  which is the price of a grammar that never sees a space.
  (`context_rules_are_the_listed_eight`)
  1. `Call`: a `(` touching an operand opens arguments.
  2. `Section`: a `.` after a call's `(` or a `,` begins a section.
  3. `Joined`: `.`, `..`, `.*` and `?` touch what they join.
  4. `Spacing`: a prefix touches its operand, and an infix operator is
     spaced alike on both sides.
  5. `EffectMark`: a `!` touching the end of a lowercase name is part of it,
     unless it begins `!=`.
  6. `LineEnd`: a line break is a token only where a line can end and
     another begin, and never inside a call, `[`, `{` or a splice.
  7. `LeadingIf`: a line beginning `if` continues the line before as a guard
     or a next condition. This costs one bit for each open `(`.
  8. `Splice`: `${` begins ordinary tokens up to the next `}`, with no
     string, `{` or comment in it. This costs one bit.
- **Two operands never stand side by side,** but for an import's `name {`.
  So the token before a `(`, `-`, `*` or `==` says what it is, and every
  construct has a word between its head and its body.
  (`operands_stand_side_by_side_only_in_an_import`)
- **Space only rejects.** (`lexes_operators_by_spacing`)
- **Indentation means nothing.** The one blank line that matters is between a
  definition and its `expect`. (`indentation_changes_no_token`)
- **No symbol table.** A capitalised word is a type or a constructor, and a
  trailing `!` an effect. The one name the parser knows is `dbg`, which may
  stand on a line alone.
- **A pattern is read as an expression,** and converted once the line shows
  what it is. So the grammar accepts forms that a later check rejects:
  `LateCheck` lists the sixteen kinds. A new form that only a pattern, or
  only a value, may contain is another. (`late_checks_are_the_listed_sixteen`)
- **Every token is a regular expression,** a string with splices included. A
  splice that could contain a string would make strings nest.
  (`one_regular_expression_reads_every_string`)
- **Size:** 10 keywords, 33 spellings of punctuation, 17 infix operators on 7
  levels, 2 prefix operators, and 60 productions with 139 alternatives. The
  editor grammar has 82 rules, 1 declared conflict and a scanner with no
  state. (`keywords_are_the_listed_ten`,
  `operators_and_their_levels_are_counted`,
  `grammar_is_no_larger_than_pinned`, `tree_sitter_declares_one_conflict`)
