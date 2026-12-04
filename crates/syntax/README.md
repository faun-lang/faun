# faun-syntax

Faun's syntax: its lexer, its parser, and the tree they read a source into.

The tree is the source as written, so a formatter or a linter reads the same tree the compiler does:

- A block holds its lines in order, a line that leaves (`c else return x`, `if c return x`) among them.
- Parentheses and sections (`.trim()`) are nodes of their own.
- A type's `expect` examples stay in its method block.
- Every node has the byte span it is written at; names and literals are spans into the source, never copies.
- Comments are space to the parser and stand in the gaps between tokens, where `lex::comments` finds them.

Nothing is desugared here. The frontend makes a leaving line an `if` over the lines after it, a section a lambda, and so on, as it resolves names into its own tree.

## Reading a source

```rust
let module = faun_syntax::parse(source)?; // Err holds every line that could not be read
let (module, errors) = faun_syntax::parse_lenient(source); // a file being written
```

`parse_lenient` answers a module however much of the source reads: each line that does not is an `Item::Error` at its span.

A module's expressions and patterns live in its `Tree`, one vector of each kind, named by `ExprId` and `PatternId`; a node holding several holds a `Run` of them. Index the tree with an id or a run: `tree[expr].kind`, `&tree[arguments]`.

`visit::Visit` walks what a module holds, in the order written: override `expr` or `pattern`, and call `visit::walk_expr` or `visit::walk_pattern` to go on inside.

## Speed

Lexing and parsing run at about 400 MiB/s on the bundled time zone database; `cargo bench -p faun-syntax --bench parse` times it beside denser written inputs.
