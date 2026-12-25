# Style

How Faun code is written, the standard library and the example libraries
first.

1. If a type can rule out a mistake, use the type before you write a check, a
   comment or a test.
2. Export only what callers need.
3. Keep signatures simple enough that people can use a function without
   reading its body.
4. Name a type after what it represents. A duration is stored as a number of
   nanoseconds, but the type is called `Duration`.
5. Write few comments. Try a better name or type first.
6. Use words that every programmer knows.
7. Write code the natural way, even if it runs slowly. The compiler should
   make it fast, and a workaround in a library hides the problem from our
   benchmarks.

## Prose

This applies to everything we write: documentation, comments, READMEs, commit
messages and pull requests.

Start from what the code does and pick one real case to describe. When you
rewrite a passage, start again from the facts. Editing the old sentences keeps
their phrasing. Then check the new text against the code, because rewrites
often lose a condition.

Avoid the patterns that AI writing is known for. The
[humanizer](https://github.com/blader/humanizer) skill lists them with
examples. These are the ones that turn up most in our own docs:

| Pattern                       | Example                                                                      | Instead                                                                                                       |
| ----------------------------- | ---------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| X, not Y                      | "Shape, not name."                                                           | Say what is true, in a full sentence.                                                                         |
| X, never Y                    | "A miss costs speed, never meaning."                                         | "The program still gives the right answer but runs slower."                                                   |
| A slogan                      | "Simple in, simple out."                                                     | Give the instruction.                                                                                         |
| Ending on what didn't happen  | "It becomes one loop and builds no lists."                                   | "It compiles to a single loop."                                                                               |
| Things that act like people   | "every sentence the compiler says"                                           | "every message the compiler prints"                                                                           |
| Announcing the next sentence  | "Four ideas explain the design:"                                             | Start with the first idea.                                                                                    |
| A bold label on every bullet  | "**Examples teach.** Put them…"                                              | Write a paragraph, or a plain list.                                                                           |
| A clause as a description     | "What each pixel holds, in this order."                                      | Use a noun: "The channels of each pixel, in order."                                                           |
| Describing in the abstract    | "It recognizes operations from the code that defines them."                  | "`+` on `Nat` is a recursive function, and the compiler can tell that it's addition."                         |
| Several ideas in one sentence | "A builder's record calls its function, so an effect's may stand on a line." | Give each idea a sentence and show the code: "`f!.{a: x}` calls `f!`. You can write it on a line of its own." |

A real contrast is fine when a reader might expect the other half, and so is
"never" in a guarantee.

## Names

**Types are nouns, functions are verb phrases.** `Allocation`, `allocate`.
A property is named for itself, `size`, without `get_`. A test reads
as a question. Use `is_`, `has_` or `can_` for a property, as in `is_empty`.
A verb or quantifier can stand alone, as in `xs.contains(x)` and
`xs.all(test)`.

**Name the target when the verb alone leaves it unclear.** On a `Result`,
`map` transforms the value in `Ok` and `map_error` transforms the reason in
`Error`. On a map, `map_values` leaves the keys alone.

**Use `set` for a supplied value and `map` for a transformation.**
`set_error(reason)` gives any error a fixed reason. `map_error(f)` computes
one from the original reason. Both leave `Ok` unchanged. Use `map_error`
also when the replacement should be computed only on failure.

Use `update` for a function applied at one key or index. Reserve `replace`
for an operation that also returns the displaced value and `swap` for
exchanging two values.

**A name is long enough that no comment is needed, and no longer.**
`slots_per_frame`, not `n`.

**Write whole words.** Use `compare`, `map_error` and `truncate`. Keep familiar
names for types (`Str`, `Int`, `Nat`), math (`abs`, `pow`) and
[operators](language/functions.md#operators) (`sub`, `mul`). The temporary
debugging call `dbg` stays short so it is easy to add and remove.

**Spell out units in names.** `Duration.of_milliseconds(250)` makes the
unit clear at the call site. Use standard symbols in output, as in `250ms`.

**Name related operations together.** Keep the same verb for the same
choice and the same ending for the same rule. Keep the shared part of a
name visible, as in `range` and `range_from`, or `is_ascii_letter` and
`is_ascii_digit`.

| Rule                        | Keep               | Drop               |
| --------------------------- | ------------------ | ------------------ |
| First `n` elements          | `keep(n)`          | `drop(n)`          |
| Every match                 | `keep_if(test)`    | `drop_if(test)`    |
| Until the first failed test | `keep_while(test)` | `drop_while(test)` |

**Use `with` for extra information.** `with_index` pairs each element with
its index. `map_with_state` carries state between calls. Use `append` to
add an element at the end of a list.

**Name constructors for what they produce.** `Map.empty`, `Map.grouped`
and `Map.counted` describe the resulting map. Use `with_` when the caller
overrides a default.
`Map.with_seed(seed)` creates an empty map with the given hash seed.

**Use standard words in names and prose.** Choose the simplest word that
keeps the meaning.

| Write                    | Not             |
| ------------------------ | --------------- |
| test                     | predicate       |
| state                    | accumulator     |
| call                     | invoke          |
| return, result           | answer          |
| pass, forward            | hand, hand on   |
| evaluate, compute, infer | work out        |
| consume                  | use up          |
| destructure, match       | take apart      |
| need, require            | ask, owe        |
| contain, store           | hold            |
| create, build            | make            |
| path, branch             | way             |
| reject, error            | refuse, refusal |
| iterate, repeat          | go round        |
| continue                 | go on           |

Much existing code uses the right-hand column. Rename what you touch.
Faun's own terms, such as clause, tag, row, effect, guard and arm, keep
their names, and so do a subject's, such as spill and dominator.

## Comments

The default is no comment. A public definition's comment is its
[documentation](#documentation). Write any other comment only for something
the code can't show:

- **Why:** the reason for a choice, or the alternative that was tried.
- **A rule the types do not enforce:** "Sorted by key, then by position."
- **A reference:** the paper, the algorithm, the specification.

Three lines at most. A longer reason goes in a note under `docs/`. Delete a
comment that restates the code, narrates it, or tells its history. When
code changes, change or delete the comments beside it in the same commit.

## Conversions

The name says what happens to the value. `X` and `T` are types:

| Name                | Returns                                               | Examples                          |
| ------------------- | ----------------------------------------------------- | --------------------------------- |
| `T.of_x(x)`         | the `T`, exactly and always                           | `Int.of_nat`, `F64.of_f32`        |
| `T.round_of_x(x)`   | the nearest `T`, ties to even                         | `F64.round_of_nat`                |
| `T.from_x(x)`       | a `Result`, whose `Error` says why it does not fit    | `U8.from_nat`, `Nat.from_str`     |
| `T.wrap(x)`         | the value modulo the destination's size               | `U8.wrap(256)` is `0`             |
| `t.to_x()`          | an `X` of the same value; on an `X`, the value itself | `to_nat`, `to_int`                |
| `t.inspect()`       | the value as Faun source writes it                    | a `Str` in quotes                 |
| `t.to_rfc3339()`, … | text in a format, named for the format                | `Str.hex`, `message` for an error |

- **`T.from_utf8(bytes)` is the `T` that UTF-8 text spells:** for `Str` the
  text, for a number its value. Program input is bytes, so this is the
  direct path from input to a value.
- **Parsing undoes `inspect`:** `T.from_str(v.inspect())` is `Ok(v)` for
  every number. One leading `+` is accepted. Digits past a word's largest
  value are `Error(TooBig)`, and anything else is `Error(Malformed)`.
- **There is no `as_` or `into_`.** Faun has no borrows to distinguish.

A generic function requires a conversion by name, `where a.from_nat : Nat
-> Result(a, e)`, so a name is an interface a type opts into:

- Offer `from_x` beside an `of_x` that cannot fail, with the empty error
  `Result(T, [])`, so generic code can require it of every type.
- Offer `round_of_x` at both floats whenever either may round from `x`.
- Offer no `from_u8` and the like. Every word has an exact `to_nat`.

## Lookups and failures

- **A lookup that may miss returns a `Result`,** and has no twin that takes
  a fallback: `list.get(i).ok_or(0)`.
- **An out-of-bounds write leaves the list unchanged.** `list.set(i, x)`
  returns the list. `list.replace(i, x)` also returns the displaced value,
  or `x` itself on a miss.
- **`update(key, change)`** changes a value by a function.
  `update_or(key, missing, change)` changes `missing` where there is none.
- **Use `try_` to propagate callback errors.** On both `List` and `Result`,
  `map` keeps the callback's return value as is. `try_map` takes a callback
  that returns a `Result` and propagates the first `Error`. The same rule
  pairs `fold` with `try_fold` and `each!` with `try_each!`.
- **`checked_x`** returns an `Error` where `x` returns a value that could hide
  a mistake: `n - 5` is `0` below five, `n.checked_sub(5)` is
  `Error(Negative)`.
- **`x_unchecked`** skips a check its caller has made. Its documentation
  says what the caller must guarantee. Offer one only where the check costs
  more than the work it guards.

### Error tags

**Name the cause.** A library returns a tagged failure such as `Error(TooBig)`.
Omit the operation and the word `Error` from the tag. Use the same tag and
payload for the same cause across modules. List only failures the operation
can report. Turn tags into messages when the program reports them.

| Tag           | When to use it                                               |
| ------------- | ------------------------------------------------------------ |
| `Missing`     | A key, field, match, separator or path is absent.            |
| `Empty`       | An operation such as `first` needs at least one element.     |
| `OutOfBounds` | A position is outside the valid range.                       |
| `Malformed`   | Input violates a format rule, as in a path with a zero byte. |

**Choose the tag by what the caller asked for.** The same empty list can
give three different errors.

```ruby
names : List(Str)
names = []
expect names.find(|name| name == "Ada") == Error(Missing)
expect names.min_on(Str.size) == Error(Empty)
expect names.get(0) == Error(OutOfBounds)
```

Use `Not` for a failed property (`NotAscii`, `NotUtf8`, `NotFinite`) and
`No` for an unavailable resource (`NoSpace`, `NoEntropy`). Keep
`Other(code)` for an unclassified platform error.

**Let callers decide when to distinguish two misses.** With `?`, the same
tag appears only once in the result. Use `set_error` at the lookup to say
which one failed. Use `map_error` to keep the original cause inside a new tag.

```ruby
pick : (Map(Str, List(Nat)), Str) -> Result(Nat, [Missing])
pick(groups, name) -> groups.get(name)?.find(|n| n > 0)
expect pick(Map.empty, "a") == Error(Missing)
expect pick(Map.of_list([("a", [0])]), "a") == Error(Missing)

pick_with_reason : (Map(Str, List(Nat)), Str) -> Result(Nat, [UnknownGroup, NoPositiveNumber])
pick_with_reason(groups, name) -> (
  group = groups.get(name).set_error(UnknownGroup)?
  group.find(|n| n > 0).set_error(NoPositiveNumber)
)
expect pick_with_reason(Map.empty, "a") == Error(UnknownGroup)
expect pick_with_reason(Map.of_list([("a", [0])]), "a") == Error(NoPositiveNumber)
expect pick_with_reason(Map.of_list([("a", [0, 2])]), "a") == Ok(2)
```

## The shape of a library

- **A module mainly contains one type,** its methods and any helpers that
  only they use. The root module exports the public surface.
- **Group a function with the type it takes, produces or validates.**
  `Str.is_utf8` tests the input to `Str.from_utf8`. Export other functions
  plainly, as in `crc32(bytes)`. An importer can rename them.
- **Prefer operations that work for one value or many.** A single entry
  fits `Map.of_list([("a", 1)])`. Add a separate constructor only when it
  lets the caller do something new.
- **A sealed type's field is read through a getter of its name,**
  `count(c) -> c.count`, and changed through `with_count(c, n)`. Write one
  only where a caller needs it.
- **Prefer composition to a combined method.** `base.pow(e) % m`, not
  `pow_mod`. Keep a combined operation that names a distinct task, or
  promises what the composition does not: `fma(a, b, c)` rounds once.
- **Define an operator only where it has one obvious meaning**
  ([operators](language/functions.md#operators)).
- **Don't add a second function because it's faster.** The language
  promises nothing about running time, and the compiler should make the first
  one fast.

### Names that packages share

Someone who knows one package should find the next one familiar. Use these
names for these ideas.

| Idea                                        | Name                                      |
| ------------------------------------------- | ----------------------------------------- |
| A value as a format, and back               | `encode`, `decode`                        |
| Text as a tree or plain values              | `from_str`, or `parse` where no type fits |
| The same operation on UTF-8 bytes           | `_utf8` at the end, as in `decode_utf8`   |
| The first value of the input, and the rest  | `(value, rest)`                           |
| A value fed in pieces                       | `empty`, then `update`                    |
| Why text or bytes were rejected             | `ParseError`, `DecodeError`               |
| An error in words, for a person             | `message`                                 |
| A part of the input that breaks a rule      | `Invalid` and the part: `InvalidHeader`   |
| Text that did not parse, inside another tag | `InvalidCsv(reason)`, for the format      |
| Another number of elements than needed      | `WrongSize({expected, found})`            |
| Input that ends too early                   | `Truncated`                               |
| Input nested deeper than the library allows | `NestedTooDeep`                           |

- **Reserve `read` and `write` for effects,** and for a type that reads or
  writes a piece at a time.
- **Give a tag the same payload everywhere.** A function that uses `?` on a bare
  `Malformed` and on `Malformed(reason)` does not compile. Never add a payload
  to a tag that the standard library uses bare.
- **Give every error an `inspect`.** Without one, a failing `expect` cannot
  show it, and a program cannot print a `Result` that contains it.
- **Say how much untrusted input can cost.** Where a small input can give a
  large result, offer a limit or a way to learn the size first.

### Method order

`faun docs` groups constants, functions and methods, on the page and in its
sidebar. Each group is in source order.

- **Start with the basics.** Put constructors and simple queries first,
  then common operations before specialized ones.
- **Keep related methods together.** Put the simplest first, as in
  `map` and `try_map`. Keep pairs side by side, as in `keep`, `drop`,
  `keep_if`, `drop_if`.
- **Use the same relative order on related types.** For example, both
  `Map` and `SortedMap` have `insert`, `update`, `update_or`, then `remove`.
- **On numbers, put numeric conversions after parsing, before arithmetic.**
  Keep conversions from the same type together, as in `from_nat` and
  `round_of_nat`. Put bit patterns, byte encodings and text formats later.
- **Finish with general methods** such as `equals`, `hash_into` and
  `inspect`.

## Protocols and runners

A library for a protocol or a file format decides what bytes mean. Whatever moves the
bytes is another library, so that one protocol serves a blocking client, a server of
many and a test. [http](../examples/libraries/http/README.md) and
[websocket](../examples/libraries/websocket/README.md) are examples. What a host
offers is [the host API](language/host.md)'s.

**A protocol is a pure value.**

- **`receive(connection, bytes)` returns the connection and the events,** and
  `receive_end(connection)` the events of the input having ended. How the input was
  split never changes the events.
- **What is to be sent is returned** as a `List(List(U8))`, for `write_pieces!`. If the
  peer must be answered, a function of the event returns the answer.
- **Time and randomness are arguments.** Give a random value a type of its own, so
  that a constant is not passed by mistake.
- **The caller sets the limits,** and a declared size is compared with its limit before
  anything is stored.
- **An event is a declared type** and says what happened. The last one of a connection
  that failed has the cause as its tag.
- **Reject what two programs could read differently,** such as two lengths for one
  message. Check what is sent as well, and compute lengths rather than accept them.
- **Work is in proportion to the input,** also when it comes a byte at a time.
  Remember how far a search got.

**A runner has the effects and decides little.** It is a separate package if it needs
what the protocol does not.

- **A program is a step** from a state and an event to a state and what to do. The
  runner does all of that before the next event. What it decides itself is pure too.
- **Every wait for a peer has a limit,** for a whole request and not for each read, and
  for the first request and the close as well.
- **Whatever waits for a peer has a limit in bytes.** Stop reading from a peer that is
  behind, and drop one that is further behind.
- **To close, finish writing, read until the peer ends,** and limit that by time.
  Closing with input unread can lose the end of what was sent.
- **Return only what changed.** State that a loop rebuilds for each event is most of
  its cost. In it, count events with `U64`, and keep `Nat` for sizes.

**Test the decisions without the system, and the effects with it.**

- Give each example whole, split at every place, and byte by byte. Give a parser every
  truncation of a sample, and the sample with each byte changed.
- Run the public conformance suite if there is one, and compare with another program.
- Test an effect by everything it did in order, and not only by its last result.

## Documentation

`faun docs` shows the comment directly above a public definition. Its first
paragraph is the summary. For a type without its own comment in an imported
module, the module comment serves as the description.

**Group a long export list under comments.** `faun docs` shows a comment on a
line of its own there as the heading of the types and modules after it.

Examples are for readers, and tests check the details. Put examples in `expect`
lines directly after the last clause of a function or method. Use only names a
caller can import. A blank line ends the examples. Keep as many tests as needed
after that line, grouped by behaviour. `faun test` runs both.

**An `expect` cannot run an effect.** The example of a type that needs one is
a whole program in the type's comment, fenced with ` ```faun `, of the few
lines a newcomer would copy. A test builds those of the library.

**Usually give one to three examples.** Use up to five when a caller needs
to see several distinct behaviours. Each example should teach something
new. Omit examples that would only repeat the signature.

**Lead with an ordinary use.** Then show a boundary or failure a caller
might guess wrong. Change one input at a time and use the same inputs
across related methods. Use distinct errors to show which failure wins
and a callback such as `Str.concat` to show argument order.

- **Start with an active verb in the third-person singular, present tense.**
  The function is the implied subject. Omit its name. For example,
  "Returns the number of elements in the list." or "Splits the text at each
  separator." Save commands for instructions to the reader.
- **Reserve “Returns whether” for functions that return `Bool`.** For a
  `Result`, say what success returns and when the operation can fail.
- **Use a noun phrase for a type or value.** "The empty list, `[]`."
  A constructor that takes arguments is a function.
- **Describe the result of a pure operation.** "Returns the map with the
  key bound to the value." Values never change in place.
- **Lead with the effect for a `!` function.** "Writes the text to standard
  output." Say what can happen before a failure, what the caller gets
  back and whether it can try again.
- **Say when a function closes a resource it is passed,** since its
  signature does not. "Writes the text, then closes the file."
- **Name the error and when it occurs.** "Returns the first element, or
  `Error(Empty)` when the list is empty." Where possible, show both outcomes
  in adjacent `expect` lines.
- **Name parameters by role,** since a signature shows only types. If a
  parameter shares a name with a method, qualify the method in prose.
  In the docs for `List.keep`, `count` is the parameter and `List.count`
  links to the method.
- **Say what is returned, not how.** No running time, algorithm or copying:
  the compiler chooses, so such a claim is often untrue. Keep what a program
  can observe, such as a stable sort.
- **State the choices a caller cannot infer.** Give units in the summary
  when related operations count different things, as `Str.size` and
  `Str.pad_end` do. State bounds, tie-breaking and rounding rules. For
  callbacks, say in which order they run, when they stop and what happens
  to errors.
- **A note for maintainers goes below the signature.**
- **Stand alone.** Describe Faun as it is, not its history, nor by another
  language's name for a thing.

A library's README says what it is for and why it has its shape. API lists,
examples and measurements stay out of it.
