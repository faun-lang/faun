# Diagnostics

An error says what is wrong with the reader's code and what to type
instead. For many readers it is the first page of Faun's manual they see.

Every sentence is written in [`src/diagnostics`](../src/diagnostics),
a file per topic. The whole output for a program is in
`src/cli/tests/refused`, `refused_syntax` or `warned`, beside the program.
Run `just bless` to rewrite them, then read the diff aloud.

## Error, warning or lint

- **An error:** the program could never be what was meant.
- **A warning:** code that does nothing or cannot be what was meant: an
  unused name, a dropped `Result`, a `dbg` left in, a test that is always
  true, a call that never returns. It is fine for the next five minutes, but
  not in finished code. It states a fact, never a guess, so syntax and types
  must prove it. There are no levels or settings: each has a spelling that
  says "I meant this", such as a leading `_`. `--deny-warnings` fails on
  them. Only the package's own modules get them, since a reader cannot fix a
  dependency.
- **A lint:** a better spelling of the same meaning, as `xs.is_empty()` is of
  `xs.size() == 0`. That is taste, so the compiler says nothing, and the
  linter in [faun-tools](https://github.com/faun-lang/faun-tools) does.

## Which mistake to report

Before the words comes the choice of what to say. From best to worst:

1. **The mistake itself,** where the compiler can tell: "`xs[0]` does not read
   an element", "constructor `Low` is private to `lights`".
2. **The place it shows,** where only that is known: "argument 2 of `add` has
   the wrong type", "this condition is not a `Bool`".
3. **The rule it breaks,** as a last resort: "mismatched types", "expected
   `)`, found `x`".

- **The cause is the message.** A cause written as a note under one of its
  consequences is an error in the wrong order.
- **Report one mistake once,** and stop when the reader can act. A name that
  does not exist is reported before anything that follows from it.
- **Mark the reader's code,** never a line of the standard library or a
  dependency first.

## The parts

| Part    | Says                         | Grammar                     |
| ------- | ---------------------------- | --------------------------- |
| message | what is wrong                | a sentence from the table   |
| label   | a fact about the marked code | `this …`, or a short phrase |
| note    | the fact that makes it wrong | a statement                 |
| help    | what to type                 | an instruction, verb first  |

Only the message is required, and must be enough on its own. It says what is
wrong and leaves the fix to the help. Each other part adds a fact. One that
repeats the message is left out, since a bare caret says "here" already.

Quoted code is coloured as in a failed expectation. Only the marks are bold
and red, so they still stand out most.

An error with neither a note nor a help is right only where the message makes
the fix obvious, as in "this row names `Red` twice".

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

The subject is the reader's code, `` type `Color` `` or "this binding",
never the language in general: "this `${…}` cannot have a width", not
"a `${…}` has no width". Where types differ, the message says which value is wrong and its
label says `` expected `Nat`, found `Str` ``.

## A help works

A reader pastes a help before reading the rest, and a help that fails costs
more trust than none.

- **Typed as written, it fixes the error it is under** and keeps the meaning.
  It may reveal another mistake, never cause one. Name only definitions that
  exist, and check that a method belongs to the type.
- **Use the reader's own code.** `greet!(host)`, not `greet!(…)`. An `…` stands
  only for code nobody has written yet, or that is too long to repeat.
- **State a fix only when it is the likely one.** Where two are as likely,
  write one help that offers both: "return it, or close it".
- **Say a change in two places at once.** "Rename it to `go!`, here and where
  it is called" saves a second error.
- **Where nothing similar exists, name what does:** "its constructors are
  `Red` and `Green`".
- **Code of more than one line starts on its own line,** as the program for an
  empty file does.

## Words

1. **Present tense, third person.** The one question is ``did you mean
   `x`?``, for a similar name in scope.
2. **The code acts:** "`f` takes 2 arguments".
3. **One clause, at most one "but".** A second fact is a note.
4. **Lowercase first letter, no full stop.** A colon joins a help to code.
5. **Code in backticks, as the reader wrote it.**
6. **"Cannot"**, not "may not" or "is not allowed to". Not "illegal",
   "invalid" or "bad": say what is wrong. "Needs", not "requires" or "must".
   "Takes", not "expects".
7. **Mark the least code that is wrong.** A second label marks the code that
   explains it, such as the first of two definitions.
8. **Of two large types, name the part that differs** in the label:
   `` expected `retries: Int`, found `retries: Nat` ``. Where more than one
   part does, a note shows them all, with `…` for the rest.
9. **Short.** A message fits in 80 characters and a note or help in 120,
   without its code. Each word is read by someone who is already stuck.
10. **"Here", not "the following" or "below",** since an editor shows a
    message without its surroundings.

**Write for the first week.** A reader knows the words of any language:
function, argument, type, field, list. Faun's own words need the code that
shows them, so the message is clear to someone who has never met the word:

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

Never used: structural tag, receiver, closure, unify, lowering, and any other
word for how the compiler or its types work.

## What is checked

In a debug build, what makes a message from text stops at one that breaks a
rule a machine can check: person, capitals, full stops, length and the words
no message uses. The tests of the programs above run a debug build. The rest
is for whoever reads the diff. `Diagnostic::new` is public for the tools in
faun-tools, whose messages are their own. The compiler's crates don't call it.

A broken rule of the compiler's own is reported as "this code triggers a
compiler bug", with the rule as its note.

## Considered, and left out

- **Error codes with a longer page for each.** What a reader needs goes in the
  error. A code sends them elsewhere to find it.
- **A voice.** "I cannot find" adds a character and no fact.
- **Messages in files of their own.** rustc moved its messages into
  translation files, then
  [moved them back](https://github.com/rust-lang/compiler-team/issues/959):
  each change was three edits in two languages.
