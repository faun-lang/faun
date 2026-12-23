# Diagnostics

Every sentence the compiler says is written in this crate, beside the facts
it needs. A pass finds a mistake and calls a function here with what it knows.
How a message is worded is in [the guide](../../docs/diagnostics.md).

To change a message, search this crate for its words. To see every message of
a topic side by side, read the topic's file.

## Adding a message

- **A function per message,** named for the mistake: it takes facts and
  returns a `Message`, which the pass places with `.at(module, span)`.
- **An enum where the facts travel** before they are worded, as a warning's do.
- **Facts, not phrases.** Take a name, a count or an enum such as `NameKind`.
  A parameter that is a piece of a sentence hides half of it from whoever
  reads this crate.
- **Whole format strings.** A sentence built from fragments cannot be searched.
- **A second place is an argument.** Such a function takes the sites and
  returns a `PassError`.

A pass cannot word an error itself: what makes a message from text is private
to this crate.

## Why one crate

`syntax`, `frontend` and `cli` all report errors, so the words are below all
three. Each topic keeps its own file. One list of every message, as Swift and
Clang have, needs a small language for its conditions. Separate text files,
which rustc used and then removed, put each message in three places.
