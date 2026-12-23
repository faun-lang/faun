# Diagnostics

An error says what is wrong with the reader's code and what to type
instead. The words of every message are in `src/cli/tests/refused`,
`refused_syntax` and `warned`, beside the program that gets it. Run the
`refused` test with `FAUN_BLESS=1` to rewrite them, then read the diff aloud.

## Error, warning or lint

- **An error:** the program could never be what was meant.
- **A warning:** a fact that is fine for the next five minutes, but not in
  finished code: an unused name, a dropped `Result`, a `dbg` left in, a test
  that is always true. It states a fact, never a guess. There are no levels
  or settings: each has a spelling that says "I meant this", such as a
  leading `_`. `--deny-warnings` fails on them. Only the package's own
  modules get them, since a reader cannot fix a dependency.
- **A lint:** one spelling is better than another. That is taste, so the
  compiler says nothing, and the linter in
  [faun-tools](https://github.com/faun-lang/faun-tools) does.

## The parts

| Part    | Says                         | Grammar                     |
| ------- | ---------------------------- | --------------------------- |
| message | what is wrong                | a sentence from the table   |
| label   | what the marked code is      | `this …`, or a short phrase |
| note    | the fact that makes it wrong | a statement                 |
| help    | what to type                 | an instruction, verb first  |

Only the message is required, and must be enough on its own.

| Problem           | Message                                     |
| ----------------- | ------------------------------------------- |
| nothing found     | unknown _kind_ `x`                          |
| no such part      | _subject_ has no _kind_ `x`                 |
| not allowed       | _subject_ cannot _verb_ …                   |
| something missing | _subject_ needs …                           |
| wrong kind        | _subject_ is a …, not a …                   |
| wrong count       | _subject_ takes 2 _things_, but 1 was given |
| written twice     | _subject_ names `x` twice                   |
| cases left out    | _subject_ does not handle …                 |
| types differ      | mismatched types                            |
| wrong token       | expected `->`, `:` or `=`, found `x`        |
| system failure    | cannot read `main.fn`: _the system's words_ |
| any other fault   | _subject_ _verb_ …, in the present tense    |

The subject is the reader's code, `` type `Color` `` or "this binding",
never the language in general.

## Wording

1. **Present tense, third person.** The one question is ``did you mean
   `x`?``, for a similar name in scope.
2. **The code acts:** "`f` takes 2 arguments".
3. **One clause, at most one "but".** A second fact is a note.
4. **Lowercase first letter, no full stop.** A colon joins a help to code.
5. **Code in backticks, as the reader wrote it.**
6. **"Cannot"**, not "may not" or "is not allowed to". Not "illegal",
   "invalid" or "bad": say what is wrong. "Needs", not "requires". "Takes",
   not "expects".
7. **Mark the least code that is wrong.** A second label marks the code that
   explains it.
8. **Report one mistake once,** and stop when the reader can act.
9. **Of two large types, show what differs,** with `…` for the rest.

A test checks what a machine can: person, capitals, full stops and the
words no message uses.

A broken rule of the compiler's own is reported as "this code triggers a
compiler bug", with the rule as its note.
