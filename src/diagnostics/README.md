# Diagnostics

This crate has the text of every message that the compiler prints. When a pass
finds a mistake, it calls a function here with the facts, such as a name or a
count, and the function writes the message. [The
guide](../../docs/diagnostics.md) explains how to word one.

To change a message, search this crate for its words. To compare all the
messages about a topic, read the topic's file.

## Adding a message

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
that they can depend on. Swift and Clang keep all their messages in one list,
which needs a small language for the conditions in a message. rustc kept its
messages in separate text files for a while, so each message was in three
places.
