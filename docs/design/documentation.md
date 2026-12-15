# Documentation websites

This note owns `faun docs`: how a package's public surface becomes a
static website, what a page shows, and how a library publishes one. The
first version is built. What is still open is at the end.

## What others do

| Tool              | Run as             | A definition shows                        | Hosted                    |
| ----------------- | ------------------ | ----------------------------------------- | ------------------------- |
| Rust's rustdoc    | `cargo doc`        | signature, comment, examples, source link | docs.rs builds each crate |
| Roc               | `roc docs`         | signature, comment                        | the package's own site    |
| Gleam             | `gleam docs build` | signature, comment                        | HexDocs, on publish       |
| Elm               | `elm make --docs`  | signature, comment                        | package.elm-lang.org      |
| Haskell's Haddock | `cabal haddock`    | signature, comment, source link           | Hackage, on upload        |
| Go                | `go doc`, pkgsite  | signature, comment, runnable `Example`s   | pkg.go.dev, on fetch      |
| DevDocs           | a separate scraper | other tools' pages, searched as one       | devdocs.io                |

Every language tool is a command of the compiler or its build tool, reads
the compiler's own parse, and writes static files. Each takes the
documentation from comments beside the definition, and the type from the
signature or the checker. Go and Rust show examples that the test runner
checks. rustdoc, Haddock and DevDocs search on the page, from an index
loaded with it, with no server. rustdoc and Haddock link to the source;
none shows it in place.

## The command

`faun docs PATH -o DIR` checks the package at `PATH` and writes its website
into `DIR`, `site` by default. A package that does not check has no
website, so a page never shows code that fails to compile.

It is its own command and not part of `faun bundle`. A bundle is the same
bytes every time and contains source only; a website is for readers and
changes with the compiler that writes it. A release runs both.

## What a page shows

The pages follow the root module's export list, in its order:

- **The package's page** shows the root module's comment, the types and
  modules it exports, and its functions.
- **A type's page** shows its declaration, with its constructors where it
  is exported as `T.*` and its name alone where they are private, then its
  methods.
- **An exported module** gets a directory with pages of its own.

Each definition is shown in this order:

- **The first paragraph of the comment directly above it,** with no blank
  line between: a one-sentence summary of what it returns or does.
- **Its signature, as written,** with each documented type linked to its
  page, and its whole source folded beneath. Faun definitions are short, so
  the source often says more than a comment could. A definition written
  without a signature shows the type the checker infers, as a signature
  would write it: variables named `a`, `b`, … in the order they appear,
  and bounds in a `where`.
- **The rest of the comment,** in quieter text: edge cases, cost and
  related definitions. The summary stays beside the signature, and the
  detail is there for whoever reads on.
- **Its examples,** the `expect` lines directly beneath it, as `faun test`
  finds them ([modules](../language/forms/modules.md#examples)). They are
  shown as written, with no heading: `expect` already says what they are.
  They are the examples worth showing because they are run.
- **A link to its lines online,** as `base64.fn:18`, where the source has a
  known address: `--source-url`, the package's directory online, or else
  its GitHub repository at the release tag, read from the Actions
  environment or from the git remote and a tag on the checked-out commit.
  A site built from no tag links to none, so a link never shows code other
  than the release's.

`--home-url` adds a link to another site to each page's header, such as
the project's own, where the documentation is part of it.

Code in backquotes links to the definition it names, and on a type's page a
bare name finds the type's method first.

A public definition with no comment is a warning, so `--deny-warnings`
keeps a package fully documented. A long comment begins with one sentence
that reads alone, then a blank comment line, then the detail. The style
guide's [documentation comments](../development/STYLE.md#documentation-comments)
say how to write them.

Code is coloured by the compiler's lexer, so the colours follow the
language as it changes. Nothing private appears: a helper the module does
not export is reached only by reading a definition's source.

A type's page takes the type's own comment, or else its module's, since a
module mainly contains one type.

## Comments

No documentation syntax is added. A comment directly above a definition is
its documentation, and the comment at the top of a module, set apart by a
blank line, is the module's. That is how the standard library is already
written, and it is the rule examples follow. The text is read as
paragraphs, `-` lists and backquoted code, the parts of Markdown the
library's comments use.

## Search

Each site writes `search-index.js`, a list of every name with its page and
type. The search box filters it as the reader types: `/` focuses it, the
arrow keys choose and Enter opens. The index is a script and not JSON, so
the site works from files on disk, with no server.

## Files

The site is HTML, one stylesheet, and two short scripts, for search and the
menu. The compiler writes all of it, so building documentation needs
nothing but `faun`: no Node, no templates, no theme. The style follows the
reader's light or dark setting.

On a screen 900 pixels wide or less, the navigation moves into a panel
that a menu button in the header opens. Choosing a link, pressing Escape
or tapping beside the panel closes it, and the button says whether it is
open.

## Publishing

A library publishes its website to GitHub Pages from its release workflow,
in a second job beside the bundle:

```yaml
docs:
  runs-on: ubuntu-latest
  permissions:
    pages: write
    id-token: write
  environment:
    name: github-pages
    url: ${{ steps.deploy.outputs.page_url }}
  steps:
    - uses: actions/checkout@v7
    - uses: ./.github/actions/faun
    - run: faun docs src/base64.fn -o site
    - uses: actions/upload-pages-artifact@v4
      with:
        path: site
    - id: deploy
      uses: actions/deploy-pages@v4
```

It builds with the library's pinned compiler, the one its tests and
bundle use, so the job is copied rather than called from a shared
workflow, which would need a compiler pin of its own. The site shows the
latest release, as docs.rs shows a crate's latest by default.

The repository's Pages source must be set to GitHub Actions, once, in its
settings. That creates the `github-pages` environment, which deploys only
from the default branch until a rule for the release tags, `v*.*.*`, is
added to it.

Each repository has its own site, showing its latest release. One site
searching every package, as DevDocs does, and a page per older version, as
docs.rs keeps, are left out.
