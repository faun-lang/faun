# Rewriting comments in plain English

Many comments in this repository were written in a private dialect:
unusual verbs, and rules stated as riddles. This guide is for rewriting
them so that a programmer who knows Rust, and has never seen this project,
understands each one on first read.

Three things must all hold for every comment you rewrite:

1. **Sentence shape.** It is made of real sentences that say what the code
   does, returns or is.
2. **Vocabulary.** It uses standard words, not the dialect.
3. **Fidelity.** It states exactly the facts the old comment stated. None
   is changed, dropped or added.

A wrong comment is much worse than an odd one. If, after reading the code,
you are not sure what a comment means, put back the original text exactly
and list it in your report.

## What you may change

Only comment text: lines starting with `//`, `///` or `//!`. No
identifier, string literal, error message or line of code may change.
`check.py` proves this.

A comment block may become longer or shorter. Keep it attached to the same
item, with the same marker and indentation. Do not add a comment where
there was none, and do not remove one.

## How to work

1. Read the whole file first, and any other file you need to understand
   it.
2. Go through the comments from top to bottom. For each one, read the code
   it describes, and say to yourself in ordinary words what the comment
   claims about that code.
3. Write that. Do not translate word by word. Write the sentence you would
   write if you were documenting this code yourself and knew what the old
   comment knows.

## Sentence shape

- A sentence has a subject and a verb.
- One fact per sentence. Short sentences are fine.
- No chains of possessives such as "its type's X of the Y written".
- `///` on a function starts with what the function does: "Returns …",
  "Checks whether …", "Builds …". `///` on a field or type says what it
  is: "The join's result type."
- Names from the code stay in backticks, spelled exactly as in the code.

Many old comments are not sentences. They are a noun phrase, a colon and a
list of clauses. Swapping words in one does not help. Write sentences.

Before:

```rust
/// `left & right`: the right worked out where the left holds.
```

After:

```rust
/// Handles `left & right`. The right side is evaluated only in the
/// state where the left side is true.
```

Before:

```rust
/// Settle each way since `marks` whose type is now known, or with
/// `flush`, every one: what is still unknown answers its join's type.
/// Answers whether any was settled.
```

After:

```rust
/// Resolves each way added since `marks` whose type is now known.
///
/// With `flush`, resolves every way, giving any way that is still
/// unknown its join's type. Returns whether any way was resolved.
```

## Vocabulary

Replace the dialect word on the left with a standard word on the right.
Several depend on context, so read the code before choosing.

- **answers**: a function _returns_ a value; an expression _evaluates to_
  one; "answers whether" is _returns whether_; "X answers type T" is "X
  _has_ type T".
- **never answers**: _never returns_.
- **leaves, leaving**: usually _returns early_ or _exits_ a loop. For
  something that never answers, it means _never returns_. "Leaves out" is
  _omits_.
- **way**: a _path_ that produces a value: a branch, an arm, a `return`.
- **meets**: is _unified with_, or is _checked against_.
- **settled**: _resolved_. "Waits" is _deferred_.
- **works out, worked out**: _computes_, _evaluates_ or _infers_.
- **handed, hands on**: _passed_, _forwards_.
- **holds**: data _contains_ or _stores_ something. Keep "holds" where a
  condition holds, meaning it is true.
- **stands**: _appears_ or _is located_. "Stands for" is _represents_.
- **takes apart**: _destructures_, or _matches on_.
- **uses up**: _consumes_.
- **asks, asks for**: _needs_, _requires_, _requests_, or _tests_.
- **says**: _specifies_ or _determines_. "Told" is _reported_.
- **wanted**: _expected_.
- **made, built**: _created_, _constructed_.
- **refuses, refused**: _rejects_, _rejected_.
- **owes**: _requires_.
- **goes on, went on**: _continues_, _continued_.
- **goes round**: _iterates_, or _runs again_.
- **has no say in**: _does not affect_.
- **nought**: _zero_.
- **walk**: a _traversal_.
- **round**: a _pass_ or an _iteration_.

Keep a word when it is a name in the code nearby. If a struct has a field
`answer`, comments may say "answer" for that thing. Names are changed
separately, and a comment must keep matching the code.

Keep the technical terms of the file's subject, and the file's own terms
for what its code does.

## Fidelity

These are the mistakes found in earlier rewrites. Do not make them.

- **Do not change a quantifier or a condition.** "Every", "any", "some",
  "none", "only", "never", "unless", "once", "before" and "after" must
  come through with the same meaning. "Keep every register clear" must not
  become "keep registers free".
- **Do not drop a clause.** If the old comment says two things, the new
  one says two things.
- **Do not add what you learned from the code.** If the old comment says
  "a word or tag", do not write "a constructor, dual or tag" because the
  code matches three cases.
- **Keep who does what.** "A natural joined from arms" is a natural that
  results from joining arms. It is not "a natural that joins arms".
- **Keep the specific noun.** Do not replace "the arms after it" with "the
  code after it".

Dialect words can mislead. This comment is about a body whose type has no
values:

```rust
// Nothing answers `[]`, so a body of that type ends by
// leaving, as an exit does.
```

Here "leaving" does not mean "returning early". The body never returns:

```rust
// No value has type `[]`, so a body of that type never
// returns: it ends in a call such as an exit.
```

## Format

- Wrap comment lines at 80 columns.
- The first paragraph of a `///` or `//!` doc comment must be short: one
  sentence, at most three lines. Put an empty comment line after it if
  there is more to say.

## Checking

Run `python3 tools/restyle/check.py ORIGINAL EDITED`. It must print
`code: unchanged`. It also lists names in backticks that the original
file never mentions, comment lines that still use a listed word, and
lines over 80 columns. Fix each, or be able to say why it stays.

## Report

Say how many comment blocks you rewrote. List the ones you put back as the
original, and why. List every place where you are not fully sure a fact
came through exactly, with the old and the new wording.
