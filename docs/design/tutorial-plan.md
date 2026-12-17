# Tutorial plan

A skeleton for the Faun tutorial, to be filled in as the language settles.
It says what each chapter teaches, in what order and why. It shows no Faun
code on purpose: the syntax still changes, and the plan should not. The
research behind it is in the pull request that added this note.

## The reader

The reader already programs, most likely in Python, Rust or a functional
language, and has an evening. The tutorial does not explain what a function
or a list is.

At the end the reader can:

- write a command-line program of a few modules that reads its input,
  returns failures as values and checks itself with `expect`;
- read the standard library's source as the reference, since its types are
  built the way the reader built their own;
- say when an update of an immutable value writes in place and when it
  copies;
- say what Faun leaves out and what to write instead.

Each background stumbles in a different place, and the chapter that owns
the idea addresses that reader by name:

- From Python: no mutation and no loops, a match that must cover every
  case, failures that are values and not exceptions, a type error before
  the program runs, and a subtraction that stops at zero.
- From Rust: no `mut`, no borrow syntax and no lifetimes, yet files are
  still checked; no traits, only bounds by a member's name and shape; no
  stored closures; reuse in place is the compiler's decision and not
  written in the source.
- From Haskell, OCaml or Elm: functions are not values that can be stored
  or returned, there is no currying, no type classes and no laziness, and
  an effect is a mark on a name, not a type to thread.

## Format

Three formats were weighed.

- Plain chapters with tested code blocks. The `docs` test already runs
  every block in the repository's Markdown, so this needs no new tooling.
  Each block is tested as a program of its own, so a chapter cannot build
  on its earlier definitions without repeating them.
- An interactive tour, as Gleam and Go have. Readers praise these more
  consistently. It needs the compiler running in a browser, which
  Faun does not have, and a reader of the Gleam tour finished it unsure
  what the language is for.
- Literate chapters. Each chapter is one program: joined in order, its
  code blocks compile and its claims are `expect`s. A change to the
  language that breaks a chapter fails the build.

The recommendation is literate chapters in Markdown, in file order, with
no tool that reorders code. This is the form of Software Foundations and
Programming Language Foundations in Agda, the literate books that have
survived the most language changes. Knuth's form, where a tool reorders
fragments, is where the cost and the reader complaints of literate
programming concentrate. A source file with the prose in comments was the
other candidate. Markdown wins because prose is most of a tutorial, GitHub
renders it with no build, and the formatter wraps it.

It lives in the compiler's repository, in a `tutorial/` directory beside
`docs/`, so that a change to the language and the fix to the chapter are
one commit. The notes keep few examples because each is a place to update.
The tutorial is the one document that accepts that cost, which is the
reason to write its chapters late.

It is tested by the `docs` test, which joins the blocks of a file under
`tutorial/` into one program and runs `faun test` on it. A program that a
chapter shows being rejected is a block marked as such, checked against
the message beside it, as the rejected programs in the compiler's tests
are today. Exercise solutions are files in the same directory and are run
too.

GitHub renders the Markdown as it is. A site can build from the same files
later, and a playground can load each chapter's joined program if the
compiler ever runs in a browser.

The proof of format is chapter 5 alone, with the change to the `docs`
test, one rejected program and one exercise with its solution. Then count
how many of its lines a month of compiler commits breaks. That count says
when the other chapters are worth writing.

## Chapters

Fifteen short chapters, each about ten minutes and one idea. Three threads
run through them. The first is "from the ground up": the reader builds
numbers and lists from constructors before meeting the library's, because
no blessed types is the idea to feature and the one no other tutorial can
copy. The second is one running program, a calculator that starts as an
expression type and ends as a command-line tool in modules. The third is
exercises: each chapter ends with three to five definitions to write, each
given as `expect`s that fail until the definition is right.

Each entry gives what the chapter teaches, what the reader builds, what it
postpones, and what is unsettled. A chapter needs the ones before it
unless it says otherwise. Chapters marked unsettled are written last.

### 1. A first program

A program is definitions and claims about them, and the compiler checks
both. The reader writes one function with two `expect`s and runs them,
then runs hello world without having it explained. Postpones `!`, the host
and every type. Unsettled: how Faun is installed.

### 2. Values

A value never changes, and a name can be bound again. The reader builds a
record and a new one that differs in a field, and sees that the first is
as it was. Promises, in one paragraph, that this is not slow, and points
to chapter 13. Postpones how. This is the Python reader's chapter.

### 3. Clauses

A function is a clause for each case, and the clauses must cover every
value. The reader leaves a case out and reads the compiler's message, the
first of many: reading a rejection is taught as a skill. Postpones guards
and the other matching forms. Unsettled: the matching forms beyond
clauses changed recently.

### 4. Tags

A type of the reader's own is a list of its cases. The calculator starts
here as an expression type and a function that evaluates it. Postpones
structural tags and rows to chapter 10.

### 5. Numbers from nothing

A number is zero or the one after a number. The reader declares that
type, writes addition in two clauses, and is then shown that the library's
`Nat` is the same declaration and that the compiler runs both as machine
arithmetic. Also here: numbers have no upper limit, subtraction stops at
zero, and division by zero is zero. Postpones fixed-width numbers and
floats to chapter 14. Unsettled: how much of the reader's own type is
recognized; see the open questions. The reader's type also needs its
equality derived before an `expect` can compare it, so derived members
are introduced here in one sentence.

### 6. Lists from nothing

A list is empty or an element and a list, and a walk is a function that
calls itself. The reader declares a list, writes its length and its map,
then meets the library's `List` as the same thing. States that there are
no loops and that a walk of any length runs in constant stack. Postpones
folds.

### 7. Folds and passed functions

Most walks are a library method already. The reader rewrites chapter 6's
walks as folds and passes a lambda. States plainly that a function can be
passed but not stored or returned, and what to write instead. This is the
functional reader's chapter. Unsettled: local functions are an open
question.

### 8. Text and maps

A string is bytes, and a map is a value like any other. The reader builds
a word count, the second small program. Postpones hashing and the sorted
collections to the reference.

### 9. Records and inferred types

Types are inferred, and a function asks only for the fields it reads. The
reader deletes a signature, sees nothing change, then reads an inferred
type back from the compiler. Covers bounds by member. Postpones aliases
and methods on the reader's own types to chapter 12.

### 10. Failures as values

A failure is a returned case that the caller must match. The calculator
gains a parser that reports malformed input, and the cases of two
failures join in one row. Postpones nothing: there are no exceptions to
come back to.

### 11. Effects and the host

A function can touch only what it is passed. The calculator reads lines
and writes results, and the reader passes one capability to one function
instead of the whole host. Hello world from chapter 1 is now explained.
Unsettled: the host's contracts are still being designed; written last.

### 12. Resources

A file must be closed exactly once on every path. The reader drops a
file, uses one after closing it, and reads both rejections. This is the
Rust reader's chapter: the check they know, with no syntax for it.
Unsettled: as chapter 11.

### 13. Modules and tests

A module exports what it lists, and an `expect` beneath a definition is
its example and its test. The calculator is split into modules, and the
reader opens the standard library's source and finds it reads like their
own. Unsettled: packages and their versions.

### 14. Why it is fast

Updating a value that nothing else can see is a write. The reader runs
one program two ways, with one owner and with two, and measures the
difference. Covers reference counting in a paragraph, and the fixed-width
numbers. Postpones the compiler's internals to the notes.

### 15. Other machines

A target is a host, and the same program runs on each. The reader builds
the calculator for WebAssembly, and a smaller program for a machine with
64 kilobytes. Ends with what Faun leaves out and the recourse for each,
from the [anti-features](../language/anti-features.md) note. Unsettled: the targets'
hosts; written last.

## Principles

Each is followed by its evidence in a few words.

- Run something on the first page. Every tutorial studied does.
- Show the distinctive idea early. A reader of another new language asked
  "you cover `if` but not the interesting parts; where's the cool stuff?"
- One idea to a chapter, and spread the hard ones. The Brown study of
  62,000 Rust Book readers found that hard concepts packed into two early
  chapters are where committed readers leave.
- Use a thing before explaining it, once. The Rust Book's guessing game
  in chapter 2 is the part readers name as what sold them.
- Show rejected programs and read the message with the reader. The Rust
  Book does; the Brown study found "why does this fail" teaches more than
  "does this compile".
- Say what is missing where the reader would reach for it. Janet for
  Mortals, the Gleam tour and Austral are all praised for this.
- Short code, all of it shown. Crafting Interpreters keeps snippets near
  ten lines, and readers say they never copied what they did not
  understand.
- Exercises with tested answers. Their absence is the most repeated
  complaint about the Rust Book and Learn You a Haskell; Rustlings alone
  is called a syntax drill, and works when mapped to chapters.
- Grow a real program. The Gleam tour and the Roc tutorial are both
  faulted for never showing what the language is for.
- Keep the tutorial and the reference apart. "Feels like a reference
  manual" is the common complaint about the Rust Book.
- Plain voice. Readers split on a strong one: Janet for Mortals is loved
  and called off-putting for the same sentences.

From [docs/development/STYLE.md](../development/STYLE.md), these apply to the tutorial's prose:

- Use the words every programmer knows, and the table of standard words.
  Faun's own terms keep their names: clause, tag, row, effect, guard, arm,
  numeral. Define each where it first appears.
- Full sentences, one fact to a sentence, no chains of possessives.
- Prefer one more `expect` to a sentence of explanation.
- Say why, not what the code does. Do not narrate, and do not tell the
  language's history.
- An error is explained as what is wrong and what to type instead, as
  [diagnostics](../compiler/diagnostics.md) says of the compiler's errors.

## The rest of the documentation

- The reference is generated from the standard library's source: each
  member's signature, its comment and the `expect`s beneath it, which are
  already its examples and already checked. It needs a search and a page
  per type, since a single list of every function is the complaint
  readers make of Janet's own documentation. The tutorial links to it and
  never repeats it.
- The specification comes after the syntax settles. The Austral specification reads well for three
  reasons: it states its goals and argues its design before any rule, it
  writes each rule as templated prose with an accepted and a rejected
  example, and it keeps the designs it rejected. Faun's notes already
  contain the arguments, so a specification here is the rules, each linked
  to the note that owns its reason, with its examples run as the notes'
  are. Austral's weakness is sections marked out of date; checked examples
  are the defence.
- "Faun for Python programmers", and the same for Rust and for Haskell,
  are one page each: what the reader writes today beside what they write
  in Faun, and the ideas listed for that reader above, each linked to its
  chapter. Janet for Mortals explains its whole language against
  JavaScript, and a reader said of the Go tour that it is enough for
  someone who knows a language with the same concepts and not for anyone
  else.

## Prior art

- [The Rust Book](https://doc.rust-lang.org/book/): a project in chapter
  2, rejected programs as teaching, code tested in CI. Too long, and no
  exercises.
- [The Brown edition](https://rust-book.cs.brown.edu/): quizzes, and the
  measurements of where readers leave.
- [Rust by Example](https://doc.rust-lang.org/rust-by-example/): runnable
  blocks with little prose; a catalogue, not a path.
- [Rustlings](https://github.com/rust-lang/rustlings) and
  [Ziglings](https://codeberg.org/ziglings/exercises): small broken
  programs to fix, mapped to chapters.
- [Janet for Mortals](https://janet.guide/): the interesting parts first,
  a built-in REPL, and candour about flaws.
- [The Gleam tour](https://tour.gleam.run/): a lesson is a folder of one
  program and its text, compiled in the browser.
- [A Tour of Go](https://go.dev/tour/): one concept to a page, and a few
  well-spaced exercises.
- [The Koka book](https://koka-lang.github.io/koka/doc/book.html): how to
  explain reuse in place beside the code it compiles to.
- [Crafting Interpreters](https://craftinginterpreters.com/) and
  [how it was written](https://journal.stuffwithstuff.com/2020/04/05/crafting-crafting-interpreters/):
  every line shown, built and tested for each chapter.
- [Software Foundations](https://softwarefoundations.cis.upenn.edu/) and
  [Programming Language Foundations in Agda](https://plfa.github.io/):
  chapters that are checked source files, and numbers built from two
  constructors in the first chapter.
- [The Austral specification](https://austral-lang.org/spec/spec.html):
  the model for a specification.
- Literate programming:
  [the case for revisiting it](https://silly.business/blog/we-should-revisit-literate-programming-in-the-agent-era/)
  and [its discussion](https://news.ycombinator.com/item?id=47300747),
  [current tools](https://github.com/topics/literate-programming),
  [Physically Based Rendering](https://pbr-book.org/), "A Retargetable C
  Compiler: Design and Implementation" (lcc), and
  [a shelf of literate programs published as books](https://www.goodreads.com/review/list/21394355-william-adams?shelf=literateprograms).

## Open questions

- How far does recognition of a reader's own counting type go? At this
  note's commit, `faun emit barb` shows such a type's addition recognized
  as addition, but a function that converts a `Nat` to it still walks one
  step for each unit, which is what pull request 304 measured. Chapter 5
  must claim only what the reader can see for themselves.
- Does the tutorial live in this repository, where it fails the build, or
  in the examples repository, pinned to a compiler and updated in batches?
- Which reader comes first where the three conflict: Python, Rust or
  functional?
- Is the calculator the right running program, or should it be something
  closer to daily work, such as a log summary?
- Is a playground wanted, and can the compiler be built to run in a
  browser?
- Does hello world belong in chapter 1 unexplained, or should effects
  wait until chapter 11?
- Do exercise solutions ship beside the exercises or in a separate place?
- What marks the syntax as settled enough to write chapters 3, 11, 12, 13
  and 15?
