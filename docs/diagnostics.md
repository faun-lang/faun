# Diagnostics

An error message explains what is wrong with the reader's code and what to
type instead. Many people meet an error before they read any documentation.

The text of every message is in [`src/diagnostics`](../src/diagnostics),
with a file for each topic. The test programs in `src/cli/tests/refused`,
`refused_syntax` and `warned` each have a `.err` file beside them with the
whole output. Run `just bless` to rewrite these files, then read the diff
aloud.

## Error, warning or lint

- **An error** rejects a program that can't be what its author meant.
- **A warning** is for code that does nothing or can't do what was meant: an
  unused name, a dropped `Result`, a `dbg` left in, a test that is always
  true, a call that never returns. Such code is fine for five minutes while
  you work, but not in finished code. The syntax and types must prove what a
  warning says. There are no levels or settings. To show that the code is
  deliberate, write it another way, such as with a leading `_` on an unused
  name. `--deny-warnings` makes warnings fail the command. The compiler warns
  only about the package's own modules, since a reader can't fix a dependency.
- **A lint** suggests a better spelling of the same meaning, such as
  `xs.is_empty()` for `xs.size() == 0`. This is a matter of taste, so it
  belongs in the linter in
  [faun-tools](https://github.com/faun-lang/faun-tools).

## Which mistake to report

Report the first of these that the compiler can determine:

1. The mistake itself: "`xs[0]` does not read an element", "constructor `Low`
   is private to `lights`".
2. The place where the mistake shows: "argument 2 of `add` has the wrong
   type", "this condition is not a `Bool`".
3. The rule that the code breaks: "mismatched types", "expected `)`, found
   `x`".

Put the cause in the message. If the message describes a consequence and a
note gives the cause, swap them.

Report each mistake once, and stop when the reader has enough to act on. For
example, report a name that doesn't exist before any error that follows from
it.

The first mark must be on the reader's own code, even if the error also
involves a line of the standard library or a dependency.

## The parts

| Part    | Says                         | Grammar                     |
| ------- | ---------------------------- | --------------------------- |
| message | what is wrong                | a sentence from the table   |
| label   | a fact about the marked code | `this …`, or a short phrase |
| note    | the fact that makes it wrong | a statement                 |
| help    | what to type                 | an instruction, verb first  |

Only the message is required, and it must make sense on its own. It says what
is wrong, and the help says how to fix it. Every other part must add a fact.
Leave out a label that repeats the message, since the caret already shows the
place.

Quoted code has the same colours as in a failed expectation. None of it is
bold, so the bold red marks stand out.

Leave out both the note and the help only if the message makes the fix
obvious, as in "this row names `Red` twice".

| Problem           | Message                                     |
| ----------------- | ------------------------------------------- |
| nothing found     | unknown _kind_ `x`                          |
| no such part      | _subject_ has no _kind_ `x`                 |
| not visible       | _subject_ is private to `module`            |
| not allowed       | _subject_ cannot _verb_ …                   |
| something missing | _subject_ needs …                           |
| wrong kind        | _subject_ is a …, not a …                   |
| wrong type        | _subject_ has the wrong type                |
| wrong count       | _subject_ takes 2 _things_, but 1 was given |
| written twice     | _subject_ names `x` twice                   |
| cases left out    | _subject_ does not handle …                 |
| wrong token       | expected `->`, `:` or `=`, found `x`        |
| system failure    | cannot read `main.fn`: _the system's words_ |
| any other fault   | _subject_ _verb_ …, in the present tense    |

The subject is a piece of the reader's code, such as `` type `Color` `` or
"this binding". Write "this `${…}` cannot have a width", not the general rule
"a `${…}` has no width". When types differ, the message names the value that
is wrong and the label gives the types: `` expected `Nat`, found `Str` ``.

## A help works

Many readers paste the code from a help before they read the rest. If it
doesn't work, they stop trusting the others.

- Typing the help exactly as written must fix the error and keep the meaning
  of the program. It may reveal another mistake, but must never cause one.
  Name only definitions that exist, and check that a method belongs to the
  type.
- Use the reader's own code: `greet!(host)`, not `greet!(…)`. Write `…` only
  for code that hasn't been written yet or is too long to repeat.
- Offer a fix only if it is the likely one. If two are equally likely, offer
  both in one help: "close it or return it".
- If the fix changes two places, mention both. "Rename it to `go!`, here and
  where it is called" saves the reader a second error.
- If no name is similar to the unknown one, list the names that exist: "its
  constructors are `Red` and `Green`".
- Start code of more than one line on a line of its own, as the help for an
  empty file does.

## Words

1. Use the present tense and the third person. The only question to ask is
   ``did you mean `x`?``, which suggests a similar name.
2. Make the code the subject: "`f` takes 2 arguments".
3. Write one clause, with at most one "but". Put a second fact in a note.
4. Start with a lowercase letter and leave out the full stop. Put a colon
   between a help and its code.
5. Put code in backticks, as the reader wrote it.
6. Write "cannot", not "may not" or "is not allowed to". Write "needs", not
   "requires" or "must", and "takes", not "expects". Instead of "illegal",
   "invalid" or "bad", say what is wrong.
7. Mark the smallest piece of code that is wrong. Use a second label for the
   code that explains the error, such as the first of two definitions.
8. If two large types differ, name the part that differs in the label:
   `` expected `retries: Int`, found `retries: Nat` ``. If several parts
   differ, show them all in a note, with `…` for the rest.
9. Keep it short. Not counting code, a message has at most 80 characters, and
   a label, a note or a help has at most 120.
10. Write "here", not "the following" or "below", since an editor may show a
    message away from the code around it.

Write for someone in their first week with Faun. They know the words that all
languages use: function, argument, type, field, list. When you need one of
Faun's own words, show the code that it refers to:

| Faun's word            | In a message                                              |
| ---------------------- | --------------------------------------------------------- |
| row, tag               | show it: `[NotFound, *]`                                  |
| `*` in a type          | "`*` stands for what the caller chooses"                  |
| bound                  | name the clause: "the signature's `where`"                |
| type variable          | "`a` can be any type", where the reader wrote `a`         |
| consume                | what the reader calls: "close", "return"                  |
| clause, arm            | show one: `f(0) -> …`, `Ok(x) then …`                     |
| `{}`, `[]`             | "nothing" and "never returns", with the type in backticks |
| numeral, interpolation | "number", `${…}`                                          |
| constraint alias       | "set of bounds"                                           |

Don't use "structural tag", "receiver", "closure", "unify", "lowering" or any
other word for how the compiler or its types work.

## What is checked

A debug build panics when it creates a message that breaks one of the rules a
program can check: the person, the first letter, the full stop, the length and
a list of banned words. The tests run a debug build, so they catch these. The
person who reviews the diff checks the other rules. `Diagnostic::new` is
public so that the tools in faun-tools can write their own messages. Outside
`src/diagnostics`, the compiler's crates don't call it.

When the compiler finds that it has broken one of its own rules, it reports
"this code triggers a compiler bug", or "this program" if it has no location,
with the rule as a note.

## Considered, and left out

- **Error codes with a longer page for each.** The reader would have to look
  up the code to learn what the error could have said directly.
- **Messages in the first person.** "I cannot find" makes the message longer
  without adding a fact.
- **Messages in separate text files.** rustc moved its messages into
  translation files, then
  [moved them back](https://github.com/rust-lang/compiler-team/issues/959):
  each change was three edits in two languages.
