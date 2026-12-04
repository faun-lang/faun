# Diagnostics

This note owns how the compiler words what it refuses. A reader of an
error has just been stopped, is looking at their own code, and wants to
know what is wrong with it and what to type instead. Rust's and Elm's
compilers are the model: each line is about the reader's code and has a
verb.

## The parts

A diagnostic is rendered as rustc renders one, and each part has one job.

- **message**: what is wrong with this code, in one clause with no full
  stop.
- **label**: what the marked code is, or needs. It starts from the code:
  "this …".
- **note**: the fact or rule that makes it wrong, in one sentence.
- **help**: what to type instead, as an instruction, with the code.

```
error: the type variable `a` cannot take a numeral
 --> bumped.fn:2:18
  |
2 | bumped(x) -> x + 3
  |                  ^ this numeral needs `a.from_nat`
  |
  = help: add `a.from_nat : Nat -> Result(a, e)` to the signature's `where`
```

## Rules

**Say what the code did, not what the language is.** A rule of the
language stated as a maxim leaves the reader to work out how their code
broke it. Name the code and say what is wrong with it. The rule, where it
helps, goes in a note.

```
before: a binding names the whole value or takes it apart, not both
after:  this binding names the value and takes it apart at once

before: a list's rest stands last where the list is built
after:  `*rest` must come last when building a list

before: arms stand after an `is`, which says what they match
after:  these arms have no `is` before them

before: a declared type's tags are its own
after:  a declared type cannot leave its tags open with `*`
```

**Give every sentence an actor and a verb.** "Is" joining two noun phrases
defines a relationship and tells the reader nothing to do. The actor is
the code, the type or the compiler.

```
before: a numeral is its type's `from_nat` of the number written
after:  this numeral needs `a.from_nat`

before: a definition of no parameters is a value
after:  `zero()` takes no parameters: define it as a value, `zero = ...`
```

**One relation to a sentence.** A chain of possessives and "of" packs
several facts into one noun phrase: "its type's `from_nat` of the number
written" is three. Split them, or drop the ones the reader does not need.
A trailing clause that explains the rule, "whose others are a caller's",
becomes its own sentence saying who does what: "its `*` stands for tags
the caller chooses".

**Name things as the reader wrote them.** Quote the name, the type and the
number in backticks. Where a variable has a name in the source, use it and
never a number inference gave it: `a`, not `'a672`.

**Help is an instruction.** Start with the verb, and show the code to
type where it fits on the line: "add `a.neg : a -> a` to the signature's
`where`". Where there is nothing to type, leave the help out.

**Point at the place to change.** The primary span is where the reader
would edit. A second label marks the other place that explains it, and
says what that place is: "this numeral would be a `Money`".

**Stop when the reader can act.** A message, a label and a help are
usually enough. A second note needs a reason.

## Words

Use the words another language taught the reader. The notes have their own
vocabulary for some of these, which reads as a private dialect in an error.

| In an error, write        | Not                       |
| ------------------------- | ------------------------- |
| returns                   | answers                   |
| is passed, passes         | is handed, hands on       |
| on every path             | on every way it goes on   |
| returns early             | leaves                    |
| is evaluated, is inferred | is worked out             |
| consumes                  | uses up                   |
| destructures, matches     | takes apart               |
| needs, requires           | asks, asks for            |
| contains, stores          | holds                     |
| is created                | is made                   |
| means, is allowed in      | stands for, stands in     |
| catch-all                 | one that catches the rest |
| cannot infer, ambiguous   | nothing decides           |

Faun's own things keep Faun's names, since the reader will meet them
again: a clause, a tag, a row and its `*`, an effect, a section, a guard,
an arm. A number written in source is a numeral.

## Checking a message

Read it aloud as if to someone looking at the marked line.

1. Does the message say what is wrong with _this_ code?
2. Does the label make sense read straight after the marked text?
3. Could the reader type the fix from the help alone?
4. Is every "its" and "it" clear without rereading?

Every refused program in `crates/cli/tests/refused` has its message beside
it in an `.err` file, which `just bless` rewrites from what the compiler
says now. Read that diff: it is the review of a wording change.

## Open questions

- **The messages not yet reworded.** The resource errors use the words
  above. The rest still use the notes' vocabulary: about 170 message
  strings, mostly about effects, patterns, tests and callbacks.
- **Whether a numeral is a "number literal".** Rust and Elm say literal.
  "Numeral" is shorter and is the notes' word everywhere.
