# tree-sitter-faun

A tree-sitter grammar for Faun, for editors: Helix highlights, indents, and
selects by it.

`grammar.js` ports `crates/syntax/src/grammar.ebnf` rule for rule. What the
compiler's lexer reads by looking past a token, `src/scanner.c` reads here:
where a line ends, whether a name's `!` makes it an effect's, and that a
splice contains no string, brace or comment. Lines stay
flat, as in the EBNF, so a clause's body is the lines after it rather than a
node under it.

`just test` generates the parser, runs the corpus
in `test/corpus`, and reads every `.fn` file in the repository, failing on
any error. A change to `grammar.ebnf` goes here too. The generated parser in
`src/` is committed, so editors build it without the tree-sitter CLI or Node; CI fails if it is stale.

## Helix

Helix needs three things: the language, declared in `languages.toml`; the
parser, as `runtime/grammars/faun.so`; and the queries, as
`runtime/queries/faun/`. The runtime is `~/.config/helix/runtime`. The queries
here use Helix's scopes; another editor would need its own.

Declare the language in `~/.config/helix/languages.toml` with the
`[[language]]` stanza in this repository's
[`.helix/languages.toml`](../../.helix/languages.toml), which already
declares it when editing inside the repository.

Then install the parser and queries one of three ways, and check with
`hx --health faun`, which should tick the parser and all three queries.

**From a clone, with Nix.** Build the grammar and link it and its queries into
the runtime. Build again after either changes.

```sh
runtime=~/.config/helix/runtime
mkdir -p $runtime/grammars $runtime/queries
nix build .#tree-sitter-faun --out-link $runtime/tree-sitter-faun
ln -sfn ../tree-sitter-faun/parser $runtime/grammars/faun.so
ln -sfn ../tree-sitter-faun/queries $runtime/queries/faun
```

**Without a clone, with Nix.** The flake's `tree-sitter-faun` package contains
`parser` and `queries/`; link them into the runtime by hand, or with
home-manager:

```nix
xdg.configFile = {
  "helix/runtime/grammars/faun.so".source = "${faun.packages.${system}.tree-sitter-faun}/parser";
  "helix/runtime/queries/faun".source = "${faun.packages.${system}.tree-sitter-faun}/queries";
};
```

**Without Nix.** Let Helix fetch and build the grammar, which needs git and a
C compiler. Add to `languages.toml`, pinning a commit:

```toml
[[grammar]]
name = "faun"
source = { git = "https://github.com/faun-lang/faun", rev = "<commit>", subpath = "editors/tree-sitter-faun" }
```

and run:

```sh
mkdir -p ~/.config/helix/runtime/grammars ~/.config/helix/runtime/queries
hx --grammar fetch && hx --grammar build
git clone https://github.com/faun-lang/faun ~/src/faun-lang
ln -s ~/src/faun-lang/editors/tree-sitter-faun/queries ~/.config/helix/runtime/queries/faun
```

Helix fetches no queries with a grammar, hence the clone.

## Where it reads more than the compiler

The grammar reads every program the compiler reads, and rejects most of what
it rejects, but not all: an editor needs a tree, not a verdict.

- Lines may share a line, as in `f : Nat g = 1`. The compiler writes them
  one to a line, and tree-sitter would need a token at every line's end to
  check it.
- What the compiler rejects after parsing, such as a `_` left in an
  expression or a binding after a body's result, is read without complaint.
