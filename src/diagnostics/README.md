# Diagnostics

This crate has the text of every message that the compiler prints. When a pass
finds a mistake, it calls a function here with the facts, such as a name or a
count, and the function writes the message. [The
guide](../../docs/diagnostics.md) explains how to word one.

To change a message, search this crate for its words. To compare all the
messages about a topic, read the topic's file.

## Editing syntax errors and suggestions

Start in [syntax.json](syntax.json). Each entry gives the wording for one
function in [syntax](src/syntax). For example, this entry defines
`blocks::binding_with_type(name: &str, value: Option<&str>)`.

```json
{
  "id": "blocks.binding_with_type",
  "args": ["name", ["value", "…"]],
  "example": "`name : Type = value`.",
  "text": "this binding cannot have a type",
  "help": "remove the type: `{name} = {value}`"
}
```

- Keep arguments in call order. A pair gives an optional argument and
  its fallback. Omit `args` for a message with no arguments.
- Use `{name}` to insert an argument and `{{` or `}}` for literal braces.
  A message can also have a `label`, a `note` and `help`. A `fixes` entry
  gives just the suggestion in `text`. An `example` documents the function.
- Keep messages that choose between sentences or inspect the source in
  the corresponding Rust module. The parser supplies source locations.

[build.rs](build.rs) reads the catalog at build time. Rust checks the
generated calls and format strings. The compiler needs no JSON file at
runtime. Run `cargo test -p faun --test refused` to check the printed
diagnostics against the CLI fixtures.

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
