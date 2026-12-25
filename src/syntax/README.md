# Syntax

The lexer, the parser, and the tree they read a source into. This note also
owns the rules of the syntax that a reader meets, and why. The exact rules
are the [grammar](src/grammar.ebnf).

The goals: a file parses alone, with no symbol table and one token of
look-ahead; space and indentation mean nothing; few keywords.

## For a reader

- **Peers are separated by commas** everywhere, and any sequence may end
  with one, so a list written a line per element changes one line when it
  grows. Bounds after `where` are joined by `&`.
- **`(a)` groups.** A tuple has two members or more, and `(a,)` is rejected.
- **A function type's parameters are parenthesized,** as a clause's are:
  `add : (Nat, Nat) -> Nat`. One may go bare, `Nat -> Nat`.
- **A name's `!` and its `(` touch it,** as in `log!(x)`. A `(` after a space
  or a line break calls nothing: it groups.
- **Space means nothing else** outside a string: `[a -b]` is `[a - b]`. A
  missing comma can so become a subtraction, which only its type may report.
- **A line ends where what follows cannot continue it,** since two operands
  never stand side by side in one. A long condition breaks before or after
  its `&`, and `a = 1 b = 2` is two lines, which a formatter would part.
  A block's line or an arm that begins with `-` takes parentheses, `(-x)`.

```ruby
within : (Nat, Nat) -> Bool
within(total, limit) -> total > 0 &
  total < limit

expect within(3, 5)
```

**Why commas?** Every reader expects them, an argument such as `r * 10`
needs no parentheses, and a missing operator inside brackets is an error at
the gap. In a block it begins a line, `y = a` and `b`, so the value unread or
of the wrong type is what is reported. The syntax had none until September 2026, and then spacing decided what `-`, `*`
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
- **The lexer decides three things from context,** listed in `Context`.
  (`context_rules_are_the_listed_three`)
  1. `Call`: a `(` touching an operand opens arguments.
  2. `EffectMark`: a `!` straight after a lowercase name is part of it,
     unless it begins `!=`.
  3. `Interpolation`: `${` begins ordinary tokens up to the next `}`, with no
     string, `{` or comment in it.
- **Two operands never stand side by side in a line,** but for an import's
  `name {`. So the token before a `-`, `*` or `==` says what it is, a line
  needs no token to end it, and every construct has a word between its head
  and its body. (`operands_stand_side_by_side_only_in_an_import`)
- **Space and line breaks mean nothing between tokens** but before a call's
  `(`, so a formatter that keeps those touching cannot change a program.
  (`line_breaks_change_no_tree`, `a_call_touches_what_it_calls`)
- **Indentation means nothing.** After an error, the parser only reports
  nothing on the lines indented below it. (`indentation_changes_no_token`)
- **No symbol table.** A capitalised word is a type or a constructor, and a
  trailing `!` an effect. The one name the parser knows is `dbg`, which may
  stand on a line alone.
- **A pattern is read as an expression,** and converted once the line shows
  what it is. So the grammar accepts forms that a later check rejects:
  `LateCheck` lists the eighteen kinds. A new form that only a pattern, or
  only a value, may contain is another. (`late_checks_are_the_listed_eighteen`)
- **A tree is at most 1,000 levels deep,** since every pass recurses over it.
  Each expression, pattern or type inside another is a level. An operator, a
  call or a member is one above the operand before it, so a chain of them
  counts each. A list's elements and a block's lines are side by side.
  (`rejects_what_nests_too_deeply`)
- **Every token is a regular expression,** a string with interpolations
  included. An interpolation that could contain a string would make strings
  nest. (`one_regular_expression_reads_every_string`)
- **Size:** 10 keywords, 30 spellings of punctuation, 17 infix operators on 7
  levels, 2 prefix operators, and 58 productions with 146 alternatives.
  (`keywords_are_the_listed_ten`, `operators_and_their_levels_are_counted`,
  `grammar_is_no_larger_than_pinned`)
