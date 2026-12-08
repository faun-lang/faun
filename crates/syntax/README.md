# faun-syntax

Faun's syntax: its lexer, its parser, and the tree they read a source into.

The tree is the source as written, so a formatter or a linter reads the same tree the compiler does:

- A block contains its lines in order, including a line that returns early.
- Parentheses and sections are nodes of their own.
- A type's `expect` examples stay in its method block.
- Every node has the byte span it is written at. Names and literals are spans into the source, never copies.
- Comments are space to the parser, and are found in the gaps between tokens.

Nothing is desugared here. The frontend desugars as it resolves names into its own tree.

A lenient parse returns a module however much of the source reads, for a file that is being written. Each line that does not read is an error item at its span.

`cargo bench -p faun-syntax --bench parse` times lexing and parsing.
