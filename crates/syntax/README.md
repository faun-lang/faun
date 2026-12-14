# faun-syntax

Faun's syntax: its lexer, its parser, and the tree they read a source into.

The tree is the source as written, so a formatter or a linter reads the same tree the compiler does:

- A block contains its lines in order, including a line that returns early.
- Parentheses and sections are nodes of their own.
- A type's `expect` examples stay in its method block.
- Every node has the byte span it is written at. Names and literals are spans into the source, never copies.
- Comments are space to the parser, and are found in the gaps between tokens.

Nothing is desugared here. The frontend desugars as it resolves names into its own tree.

Use `parse` to require a valid module. For a formatter or linter, `parse_file` keeps the tokens and the tree together. It borrows the original source so spans also cover the exact spelling of comments and whitespace. A failed line becomes an error item, and `file.errors` contains the diagnostics.

```rust
let file = faun_syntax::parse_file("id(x) -> x  # identity\n").unwrap();
assert!(file.errors.is_empty());
for span in file.comments() {
    assert_eq!(span.text(file.source()), "# identity");
}
```

`cargo bench -p faun-syntax --bench parse` times lexing and parsing.

## Grammar invariants

Properties of the syntax to keep, or to give up on purpose. Each says what it buys, what would break it, and the test that guards it. The tests are in `src/ebnf.rs` unless another file is named. One that fails says "this changes a grammar invariant": change the line here and the number there together.

- **One token of look-ahead, over tokens.** The [written grammar](src/grammar.ebnf) is LL(1): at every choice the next token decides. That buys a parser with no backtracking, recovery a line at a time, and an editor grammar with one conflict. The parser reads a second token only to word an error or to recover from one. The look-ahead is over tokens, not characters: the lexer has already decided the nine things below. A choice that needs two tokens breaks it. Guard: `grammar_is_ll1_and_fully_used`; the `grammar_matches_parser_on_…` tests hold the parser to the grammar.
- **The lexer decides nine things from context.** This is the price of a grammar that never sees a space. `Context` in `src/lex.rs` lists them. Guard: `context_rules_are_the_listed_nine` there.
  1. `Call`: a `(` touching an operand opens a call's arguments, or a type's.
  2. `Section`: a `.` touching a member, straight after a call's `(` or a `,`, begins a section.
  3. `Joined`: `.`, `..`, `.*` and `?` touch what they join, though a `.` may begin a line.
  4. `Spacing`: a prefix `-` or `!`, a rest's `*` and a pattern's `==` touch what they take. An infix `-`, `*` or `==` is spaced alike on both sides.
  5. `EffectMark`: a `!` touching the end of a lowercase name is part of the name, unless it begins `!=`.
  6. `LineEnd`: a line break is a token only between a token that can end a line and one that can begin one, and only at the top level, in a method block's `.(` and in a plain `(`. It is none in a call's `(`, in `[`, in `{` or in a splice.
  7. `LeadingMinus`: a line beginning `-` with space after it continues the line before.
  8. `LeadingIf`: a line beginning `if` continues the line before where items are written, as a guard, or where that line has an `if` with no `else` or `return` yet. This costs one bit for each open `(`.
  9. `Splice`: in a string, `${` begins ordinary tokens up to the next `}`. A `"`, a `{` or a `#` there is an error. This costs one bit.
- **Operands never stand side by side.** A comma, an operator or a word is between any two, so the token before a `(`, `-`, `*` or `==` says what it is. For the same reason every construct has a token between its head and its body: `->`, `then`, `return`, `else`, `=`, `:`, or a lambda's closing `|`. An import's `name {` is the one exception. Any juxtaposition, `f x` or a body straight after its head, breaks it. Guard: `operands_stand_side_by_side_only_in_an_import`.
- **Space never chooses between two readings.** A spelling has one reading or none, so `[a -b]`, `x -3`, `a *b`, `f (x)` and `x .y` are rejected, and a formatter cannot change what a program means. It nearly holds: at the start of a line, `- b` continues the line above and `-b` begins a new one (rule 7), and after a line such as `log!(x)` both are programs. Guard: `lexes_operators_by_spacing` in `src/lex.rs`.
- **Indentation means nothing, and a line end means one thing.** A line break ends an item or a block's line (rule 6), and no column decides how a program reads, so code can be pasted and indented freely. It nearly holds, twice: a blank line between a definition and the `expect` below it stops the `expect` being that definition's example, which is an error in a method block; and after an error the parser reports nothing on the lines indented below the one that failed. Guard: `indentation_changes_no_token`.
- **No symbol table.** `parse` takes a source's text and nothing else. A capitalised word is a type or a constructor, a lowercase word a term, and a trailing `!` an effect, so a file parses alone and half-written. There is one crack: a block's line whose value nothing reads is rejected unless it calls an effect or a function written `dbg`. `Tree::is_effect_call` compares the spelling, so a function of your own named `dbg` passes too. No test guards this.
- **A pattern is read as an expression.** The parser converts it once the line shows what it is, and reads a line's head the same way, as a name and a call. That keeps one token of look-ahead, with no scan past a pattern for its `=` or `->`. The cost is that the written grammar reads forms that a check after it rejects, each with its own message. `LateCheck` lists the sixteen kinds:
  - what only a pattern may contain, as a value: `_`, `==name`, a range, `[*front, last]`, a `*` alone;
  - an expression that spells no pattern, as a pattern; a range pattern with no ends or with its larger end first;
  - arms that no `is` takes; a binding or an early return as a tuple's member or an arm's pattern;
  - an `is` tested again or compared; `a is B | C`; a `?` on the right of `&` or `|`; an arm that returns early inside an expression;
  - a one-member tuple, `(a,)`; a block's line whose value nothing reads;
  - a head that does not fit its line: `f() -> …`, `f -> …`, `f(x) = …`, `f! = …`, an effect passed to a pure function; a signature with parameters or a method block; a type that is a function, has a `where`, ends its tags with `*` or has a parameter that is no lowercase name; a constraint alias with no parameter;
  - a method block's line that is no method, or an `expect` there with no method above;
  - an escape, a `\u` code or an exponent that decoding rejects.

  Guards: `late_checks_are_the_listed_sixteen`, `each_late_check_rejects_what_the_grammar_reads` and `only_late_checks_reject_what_the_grammar_reads`.
- **Every token is regular.** A comment runs from `#` to the end of its line and does not nest. A numeral, a name and a character are each one regular expression, which the editor grammar writes down. So is a string: a splice ends at its first `}` and contains no `"`, so one expression finds where a string ends without reading the code inside it. A string or a record in a splice breaks it. Guard: `one_regular_expression_reads_every_string` in `src/lex.rs`.
- **Size.** 10 keywords and 33 spellings of punctuation. 17 infix operators, `is` among them, on 7 levels, and 2 prefix operators. 60 productions with 139 alternatives, counting each rule and each `|`. The editor grammar has 82 rules, 1 declared conflict and a scanner that keeps no state. Guards: `keywords_are_the_listed_ten`, `operators_and_their_levels_are_counted`, `grammar_is_no_larger_than_pinned` and `tree_sitter_declares_one_conflict`. The last two are upper bounds: lower them freely.

Where one more feature would break a property:

- **Conditions over several lines.** Continuing a choice on a line beginning `if` already cost the lexer one bit per open `(`. A second construct continued by a word that also begins a line would cost more of the same.
- **Sections.** The lexer knows a section's `.` only because it follows a call's `(` or a `,`. A section anywhere else, `[.name]` or after an operator, would be a spaced `.` that could also continue a member chain from the line above.
- **`dbg`.** It is the only name the parser knows by its spelling. A second one, or a `dbg` that can be shadowed, needs a keyword or a symbol table.
- **Pattern-only forms.** Each new one is another form the grammar reads where a value stands, and another late check. The same holds for a form only a value may contain.
- **Strings.** A splice that may contain a string or a brace makes a string nest, and the lexer keep a stack for it.
