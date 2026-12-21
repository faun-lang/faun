# faun-syntax

Faun's syntax: its lexer, its parser, and the tree they read a source into.

The tree is the source as written, so a formatter or a linter reads the same tree the compiler does:

- A block contains its lines in order, including a line that returns early.
- Parentheses and sections are nodes of their own.
- A type's `expect`s stay in its method block.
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

- **One token of look-ahead, over tokens.** The [written grammar](src/grammar.ebnf) is LL(1): at every choice the next token decides. That buys a parser with no backtracking, recovery a line at a time, and an editor grammar with one conflict. The parser reads a second token only to word an error or to recover from one. The look-ahead is over tokens, not characters: the lexer has already decided the three things below. A choice that needs two tokens breaks it. Guard: `grammar_is_ll1_and_fully_used`; the `grammar_matches_parser_on_…` tests hold the parser to the grammar.
- **The lexer decides three things from context.** This is the price of a grammar that never sees a space or a line break. `Context` in `src/lex.rs` lists them. Guard: `context_rules_are_the_listed_three` there.
  1. `Call`: a `(` after an operand on the same line opens a call's arguments, or a type's. A `(` beginning a line begins the next.
  2. `EffectMark`: a `!` straight after a lowercase name is part of the name, unless it begins `!=`.
  3. `Splice`: in a string, `${` begins ordinary tokens up to the next `}`. A `"`, a `{` or a `#` there is an error. This costs one bit.
- **Operands never stand side by side.** A comma, an operator or a word is between any two, so the token before a `(`, `-`, `*` or `==` says what it is, and a line ends where the next token cannot go on with it. For the same reason every construct has a token between its head and its body: `->`, `then`, `return`, `else`, `=`, `:`, or a lambda's closing `|`. An import's `name {` is the one exception. Any juxtaposition, `f x` or a body straight after its head, breaks it. Guard: `operands_stand_side_by_side_only_in_an_import`.
- **Space means nothing.** It separates words and the symbols it falls between, and no token's kind depends on it, so `[a -b]` is `[a - b]`, `f (x)` is `f(x)` and `x .y` is `x.y`. A formatter cannot change what a program means. Guard: `lexes_operators_whatever_the_space` in `src/lex.rs`.
- **Indentation means nothing, and a line break little.** No token marks a line's end, and no column decides how a program reads, so code can be pasted and indented freely. A line goes on with the next unless that one begins with `(`, which opens no call (rule 1); so a line beginning with an operator goes on with the one above. Lines are written one to a line, which the parser checks and the grammar writes as `BREAK`; it chooses no reading. The parser reads no blank line; which `expect`s are examples is decided after it, in the frontend. It nearly holds once: after an error the parser reports nothing on the lines indented below the one that failed. Guard: `indentation_changes_no_token`.
- **No symbol table.** `parse` takes a source's text and nothing else. A capitalised word is a type or a constructor, a lowercase word a term, and a trailing `!` an effect, so a file parses alone and half-written. There is one crack: a block's line whose value nothing reads is rejected unless it calls an effect or a function written `dbg`. `Tree::is_effect_call` compares the spelling, so a function of your own named `dbg` passes too. No test guards this.
- **A pattern is read as an expression.** The parser converts it once the line shows what it is, and reads a line's head the same way, as a name and a call. That keeps one token of look-ahead, with no scan past a pattern for its `=` or `->`. The cost is that the written grammar reads forms that a check after it rejects, each with its own message. `LateCheck` lists the sixteen kinds:
  - what only a pattern may contain, as a value: `_`, `==name`, a range, `[*front, last]`, a `*` alone;
  - an expression that spells no pattern, as a pattern; a range pattern with no ends or with its larger end first;
  - arms that no `is` takes; a binding or an early return as a tuple's member or an arm's pattern;
  - operators with no order between them, ungrouped: a comparison compared, `a == b == c`, an `is` tested again or compared, `^` beside `&` or `|`, a shift beside arithmetic, `&`, `|`, `^` or a shift; `a is B | C`; a `?` on the right of `&` or `|`; an arm that returns early inside an expression;
  - a one-member tuple, `(a,)`; a block's line whose value nothing reads;
  - a head that does not fit its line: `f() -> …`, `f -> …`, `f(x) = …`, `f! = …`, an effect passed to a pure function; a signature with parameters or a method block; a type that is a function, has a `where`, ends its tags with `*` or has a parameter that is no lowercase name; a constraint alias with no parameter;
  - a method block's line that is no method;
  - an escape, a `\u` code or an exponent that decoding rejects.

  Guards: `late_checks_are_the_listed_sixteen`, `each_late_check_rejects_what_the_grammar_reads` and `only_late_checks_reject_what_the_grammar_reads`.
- **Every token is regular.** A comment runs from `#` to the end of its line and does not nest. A numeral, a name and a character are each one regular expression, which the editor grammar writes down. So is a string: a splice ends at its first `}` and contains no `"`, so one expression finds where a string ends without reading the code inside it. A string or a record in a splice breaks it. Guard: `one_regular_expression_reads_every_string` in `src/lex.rs`.
- **Size.** 10 keywords, `else`, `expect`, `export`, `if`, `import`, `is`, `package`, `return`, `then` and `where`, and 30 spellings of punctuation. 17 infix operators, `is` among them, on 7 levels, and 2 prefix operators. 59 productions with 148 alternatives, counting each rule and each `|`. Operators are one rule, `operand { infix operand }`, ordered by a table, so pairs with no order are late checks. The editor grammar has 82 rules, 1 declared conflict and a scanner that keeps no state. Guards: `keywords_are_the_listed_ten`, `operators_and_their_levels_are_counted`, `grammar_is_no_larger_than_pinned` and `tree_sitter_declares_one_conflict`. The last two are upper bounds: lower them freely.

Where one more feature would break a property:

- **Arms.** Only `is` takes arms with guards: after a parenthesis's first line an `if` would otherwise begin a guard or the next line alike. Arms anywhere else would need a token of their own. Likewise a block's next line begins with no `-` or `==`, which the grammar says with `line-plain`; a new prefix operator would join them.
- **`dbg`.** It is the only name the parser knows by its spelling. A second one, or a `dbg` that can be shadowed, needs a keyword or a symbol table.
- **Pattern-only forms.** Each new one is another form the grammar reads where a value stands, and another late check. The same holds for a form only a value may contain. Reading a pattern by its position instead, so that only a binding's is an expression first, was built and measured: 8 more productions, about 100 more lines of parser, and the parser refusing a binding that the coverage check explains better, with its missing cases.
- **Strings.** A splice that may contain a string or a brace makes a string nest, and the lexer keep a stack for it.
