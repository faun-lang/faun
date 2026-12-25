# Syntax

This crate has the lexer, the parser, and the tree that they build from a
source file. This note also describes the syntax rules that you need when you
read Faun, with the reasons for them. The [grammar](src/grammar.ebnf) has the
exact rules.

The syntax is designed so that a file can be parsed without reading any other,
with no symbol table and one token of look-ahead. Space and indentation have
almost no meaning, and there are few keywords.

## For a reader

- Items in any sequence are separated by commas, and the last one can have a
  comma after it. If you write a list that way with one element per line, adding
  an element changes only one line. Bounds after `where` are joined by `&`.
- `(a)` is just `a` in parentheses. A tuple has at least two members, and
  `(a,)` is rejected.
- The parameters of a function type go in parentheses, as they do in a clause:
  `add : (Nat, Nat) -> Nat`. A single parameter can go without them, as in
  `Nat -> Nat`.
- A name's `!` and the `(` of a call directly follow the name, as in `log!(x)`.
  A `(` after a space or a line break starts a group instead of a call.
- Outside a string, space has no other meaning, so `[a -b]` is `[a - b]`. If
  you forget a comma, you can get a subtraction, and then only a type error
  may show it.
- A line ends where the next token can't continue it, because a line never has
  two operands side by side. You can break a long condition before or after
  its `&`. `a = 1 b = 2` is two lines, which a formatter would put on separate
  lines. If a line of a block or an arm begins with `-`, put it in parentheses:
  `(-x)`.

```ruby
within : (Nat, Nat) -> Bool
within(total, limit) -> total > 0 &
  total < limit

expect within(3, 5)
```

**Why commas?** Every reader expects them, and an argument such as `r * 10`
needs no parentheses. If you leave out an operator inside brackets, the error
points at the gap. In a block, the rest starts a new line, so `y = a * 2 b` is
read as `y = a * 2` and then `b`. The compiler then reports that the value of
one of those lines is unused or has the wrong type. Until September 2026 the
syntax had no commas, and spacing decided what `-`, `*` and `|` meant. Commas
make lines about 3% longer, mostly in clause heads.

**Why does `|` have three readings?** It is the "or" of `Bool`, it separates
the alternatives of a pattern, and it surrounds a lambda's parameters. The
position decides which one is meant. Using the words `and` and `or` for
conditions would change every condition. Instead, alternatives after `is` need
parentheses: `x is (A | B)`.

## For a tool

The tree matches the source as written. It has the lines in order, nodes for
parentheses and sections, and a byte span on every node, and it isn't
desugared. `parse` requires a valid module. `parse_file` also works on a file
that is still being written, and returns the tokens, the comments and the
errors along with the tree:

```rust
let file = faun_syntax::parse_file("id(x) -> x  # identity\n").unwrap();
assert!(file.errors.is_empty());
for span in file.comments() {
    assert_eq!(span.text(file.source()), "# identity");
}
```

## Grammar invariants

The grammar has these properties, and tests in `src/ebnf.rs` and `src/lex.rs`
check most of them. If you decide to give one up, change its entry here and the
number in its test together.

- **The grammar is LL(1) over tokens.** The parser reads a second token only to
  choose the words of an error. (`grammar_is_ll1_and_fully_used`)
- **The lexer decides three things from context.** `Context` lists them.
  (`context_rules_are_the_listed_three`)
  1. `Call`: a `(` directly after an operand opens the arguments of a call.
  2. `EffectMark`: a `!` directly after a lowercase name is part of the name,
     unless it begins `!=`.
  3. `Interpolation`: ordinary tokens follow `${` up to the next `}`. They
     can't include a string, a `{` or a comment.
- **Two operands never stand side by side in a line,** except in an
  import's `name {`. The parser can therefore tell what a `-`, `*` or `==`
  means from the token before it, and a line needs no token to end it. Every
  construct has a word between its head and its body.
  (`operands_stand_side_by_side_only_in_an_import`)
- **Space and line breaks mean nothing between tokens,** except before the `(`
  of a call. A formatter that adds no space there and removes none before other
  parentheses can't change a program.
  (`line_breaks_change_no_tree`, `a_call_touches_what_it_calls`)
- **Indentation means nothing in a valid file.** After an error, the parser
  reports no more errors on the lines indented below it.
  (`indentation_changes_no_token`)
- **The parser has no symbol table.** A capitalised word is a type or a
  constructor, and a name that ends in `!` is an effect. The only name that the
  parser knows is `dbg`, because a call of it can be a line of its own.
- **A pattern is read as an expression** and converted once the rest of the
  line shows that it is a pattern. The grammar therefore accepts some forms
  that a later check rejects. `LateCheck` lists the eighteen kinds. If you add a
  form that is only allowed in a pattern, or only in a value, it needs a new
  kind there. (`late_checks_are_the_listed_eighteen`)
- **A tree is at most 1,000 levels deep,** because every pass recurses over
  it. An expression, pattern or type inside another is one level deeper. An
  operator, a call or a member is one level above the operand before it, so
  each link of a chain adds a level. The elements of a list are all on the same
  level, and so are the lines of a block.
  (`rejects_what_nests_too_deeply`)
- **A regular expression can match every token,** including a string with
  interpolations. If an interpolation could contain a string, strings would
  nest. (`one_regular_expression_reads_every_string`)
- **Size:** the grammar has 10 keywords, 30 spellings of punctuation, 17 infix
  operators on 7 levels, 2 prefix operators, and 58 productions with 146
  alternatives.
  (`keywords_are_the_listed_ten`, `operators_and_their_levels_are_counted`,
  `grammar_is_no_larger_than_pinned`)
