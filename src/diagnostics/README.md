# Diagnostics

This crate has the text of every message that the compiler prints. When a pass
finds a mistake, it calls a function here with the facts, such as a name or a
count, and the function writes the message. [The
guide](../../docs/diagnostics.md) explains how to word one.

To change a message, search this crate for its words. To compare all the
messages about a topic, read the topic's file.

## Editing syntax errors and suggestions

Start in [the catalog](src/syntax/catalog.rs). Each section gives the wording
for one [syntax module](src/syntax). For example, this entry defines
`blocks::binding_with_type(name: &str, value: Option<&str>)`.

```text
/// `name : Type = value`.
binding_with_type(name, value = "…") "this binding cannot have a type"
    help "remove the type: `{name} = {value}`";
```

- Keep arguments in call order. A plain name takes a `&str`. A default
  makes it an `Option<&str>`. Write other types explicitly, as in `limit: u32`.
- Use `{name}` to insert an argument and `{{` or `}}` for literal braces.
  Keep each sentence together. A message can have a `label`, a `note` and
  one or more `help` lines. A `fixes` entry gives just the suggestion.
- If the wording changes when an argument is missing, give its type as
  `Option<&str>` and put the two wordings in parentheses, as in
  `help (alone => "remove the comma: {alone}" | "remove the comma")`.
- Use `///` to document the example. Keep messages that inspect the source
  or depend on several choices in the corresponding Rust module.

The `messages!` macro defines the functions. Rust checks their arguments
and format strings. Run `cargo test -p faun --test refused` to check the
printed diagnostics against the CLI fixtures.

## Adding a message in Rust

- Write one function for each message, named after the mistake. It takes the
  facts and returns a `Message`, and the pass adds the location with
  `.at(module, span)`.
- If the facts have to be stored before the message is written, define an
  enum for them, as `Warning` does.
- Take a name, a count or an enum such as `NameKind` as a parameter. Don't
  take part of a sentence, because then you can't read the whole message in
  this crate.
- Write each sentence as one format string, so that a search finds it.
- If the message also marks a second place, take the locations as arguments
  and return a `PassError`.

A pass can't create a `Message` from its own text, because `Message::new` is
private to this crate. The exception is `defect`, which takes a description of
the compiler's rule that was broken.

## Why one crate

`syntax`, `frontend`, `cli` and others all report errors, so they share a crate
that they can depend on. Keeping conditional wording in Rust lets us use
the same data types and control flow as the rest of the compiler.
