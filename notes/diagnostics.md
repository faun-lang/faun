# Diagnostics

An error says what is wrong with the reader's code and what to type
instead. Every error is built from the same few sentences, so a reader who
has seen one can predict the next.

```
error: this binding cannot contain alternatives
 --> main.fn:4:3
  |
4 |   (A(x) | B(x)) = value
  |   ^^^^^^^^^^^^^
  |
  = help: test the value: `value is (A(x) | B(x)) else return …`
```

## The parts

| Part    | Says                         | Grammar                     |
| ------- | ---------------------------- | --------------------------- |
| message | what is wrong                | a sentence from the table   |
| label   | what the marked code is      | `this …`, or a short phrase |
| note    | the fact that makes it wrong | a statement                 |
| help    | what to type                 | an instruction, verb first  |

Only the message is required. A fix goes in the help, never in the
message.

## The message

Write one of these. Add a row only when none fits.

| Problem           | Sentence                                    |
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

The **subject** is the reader's code: a name in backticks, its kind and
name (`` type `Color` ``), or `this` or `these` and a noun ("this
binding"). It is never the language in general, so not "a binding
cannot …".

A warning is built from the same parts and sentences, and starts with
`warning` in place of `error`. Its help gives the spelling that keeps the
code as it is, such as a leading `_`. [Warnings and lints](lints.md) says
what deserves one.

## Grammar

1. **Present tense, third person.** Never "I", "we" or "you". The one
   question is ``did you mean `x`?``, which only a similar spelling gets.
2. **The code acts.** "`f` takes 2 arguments", not "2 arguments are
   expected by `f`". Where the compiler acts, call it "the compiler".
3. **One clause, at most one "but".** A second fact is a note.
4. **Lowercase first letter, no full stop.** Join a help to its code with
   a colon: "group the alternatives: `x is (A | B)`".
5. **Code in backticks, as the reader wrote it.** `a`, never `'a672`.
6. **Cannot, not "may not", "must not" or "is not allowed to".** Not
   "illegal", "invalid" or "bad": say what is wrong.

## Choosing what to say

- **Mark the least code that is wrong**, where the reader would edit. A
  second label marks the code that explains it.
- **Make the message enough on its own.** An editor may show only that.
- **Say why a type was expected** where the code decides it: a condition,
  an argument, an earlier branch, a signature.
- **Show what differs in a pair of large types.** `…` stands for the parts
  that agree: expected `{age: Nat, …}`, found `{age: Str, …}`. Small types
  are shown whole.
- **Suggest a spelling only when it is close and in scope.** A wrong guess
  costs more than none. `spelling::closest` decides.
- **Report one mistake once.** Leave out what follows from it.
- **Stop when the reader can act.** A second note needs a reason.

## Words

| Write                 | Not                          |
| --------------------- | ---------------------------- |
| returns               | answers                      |
| passes                | hands, hands on              |
| on every path         | on every way it goes on      |
| returns early         | leaves                       |
| evaluates, infers     | works out, decides           |
| consumes              | uses up                      |
| destructures, matches | takes apart                  |
| needs                 | asks, requires, wants        |
| contains              | holds                        |
| takes                 | expects, accepts (arguments) |
| creates, builds       | makes                        |
| catch-all             | one that catches the rest    |
| group                 | bracket                      |

Faun's own terms keep their names: clause, tag, row, effect, section,
guard, arm, numeral. A declared type has constructors, and a row has tags.

## Bugs in the compiler

A pass that runs after checking may find a rule of the compiler's own
broken. The program is not at fault, so every such error is "this code
triggers a compiler bug", with the broken rule as its note.

`defect("a called definition is missing")` creates one. It has no place,
and only an error with a place can leave a pass, so `or_defect_at` gives
it the expression or the definition the pass was reading.

## Where the words live

A stage reports an enum of facts, and one file beside it turns them into
sentences. `resolve/errors.rs` is the pattern to copy. Convert another
stage when its messages are next reworded. Every stage's warnings are in
`warnings.rs`: a stage adds one and goes on.

Each rejected program in `crates/cli/tests/refused` has an `.err` file
with its whole output. Those whose syntax is wrong are in
`refused_syntax`, and those accepted with warnings in `warned`. Run `just bless` to rewrite them, then read the diff
aloud. A test checks the rules a machine can: person, capitals, full stops
and the words no message needs.

The parser's one-off errors are worded where they are found. Those for a
token it did not expect are in `unexpected.rs`, and `foreign.rs` recognises
the syntax of other languages. It suggests a fix only where the tokens leave
no doubt what was meant.

## Open questions

- **A misused option** of the `faun` command is worded by the argument
  parser's library, not by this guide.
