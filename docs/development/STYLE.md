# Style

This note owns how Faun code is written, the standard library and the
example libraries first: its names, how a library shapes and documents
what it offers, and its comments. Rust's
[API guidelines](https://rust-lang.github.io/api-guidelines/naming.html)
are the nearest counterpart. Where Faun differs, this note says why.

The language changes fast. Code that explains itself survives that.
Comments, long docs and clever names do not.

## What matters most

1. **Let types do the work.** If a mistake can be made impossible with a
   type, do that before writing a check, a comment or a test for it.
2. **Keep the surface small.** Export what callers need. Everything else
   stays private.
3. **Simple in, simple out.** Spend the effort on what a function takes
   and returns. A good signature hides the complexity behind it.
4. **Fast data behind a good name.** Use the efficient representation, and
   wrap it in a type named for what it means, not how it is stored.
5. **Write few comments.** Fix the name or the type first. Keep a comment
   only for what the code cannot say: why.
6. **Use the words every programmer knows.** Returns, passes, evaluates,
   consumes. Not a vocabulary of our own.

## Names

**Types are nouns, functions are verb phrases.** `Allocation`,
`allocate`. A function that returns a property of its argument is named
for it, `len`, without a `get_` prefix. A function that answers yes or no
starts with `is_`, `has_` or `can_`. A conversion is named as
[conversions](#conversions) says.

**A name is long enough that no comment is needed, and no longer.**
`slots_per_frame`, not `n`, and not
`the_number_of_slots_each_frame_is_given`.

**Write whole words, not abbreviations.** `count`, not `cnt`;
`position`, not `pos`. The few that std already has, such as `Str`, `len`,
`cmp` and `dbg`, stay because they are typed constantly. Do not add new
ones.

**Use standard words**, in names as much as in prose:

| Write                    | Not             |
| ------------------------ | --------------- |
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
| report                   | tell            |
| iterate, repeat          | go round        |
| continue                 | go on           |
| expected                 | wanted          |
| zero                     | nought          |

Much existing code uses the right-hand column. Do not copy it, even in a
file that is full of it. Rename what you touch.

Faun's own terms keep their names: clause, tag, row, effect, guard, arm,
numeral. So do the terms of a subject, such as spill, live range and
dominator.

## Comments

A public definition's comment is its [documentation](#documentation). Any
other comment is the exception.

**The default is no comment.** Before writing one, try in this order: a
better name, a smaller function, a type.

**Never comment what the code does or how.** That is the code's job. A
comment that says it will be wrong after the next change.

A comment earns its place only when it says something the code cannot:

- **Why.** The reason for a choice, the alternative that was tried, the
  measurement that decided it.
- **A rule the types do not enforce.** "Sorted by key, then by position."
  First try to make a type enforce it.
- **A reference.** The paper, the algorithm's name, the format's
  specification.

Keep such a comment short: three lines at most. If a reason needs more, it
belongs in a note under `docs/`, with a one-line pointer.

**When in doubt, delete.** The history keeps the old text. A comment that
is out of date is a bug, so when code changes, the comments beside it are
changed or deleted in the same commit.

Delete on sight a comment that:

- **Restates the code or the signature.** `# The number of values.` above
  a private `count`.
- **Tells history.** "Previously", "now", "no longer". That belongs in
  the commit message.
- **Narrates.** "First we …, then we …". The code is in that order.

**When a comment is kept, write it plainly.** Full sentences with a
subject and a verb. One fact to a sentence. No chains of possessives. The
standard words above.

## Conversions

Name a conversion by the source or destination type, unless the caller is
choosing a particular way to lose information:

- **`T.of_x(x) -> T`** builds a `T` from an `x`, exactly and always:
  `Int.of_nat`, `F64.of_f32`. The one exception is a float's `of_decimal`,
  the hook a numeral with a point or an exponent calls, which rounds as the numeral does
  ([floats](../language/values/floats.md)).
- **`T.round_of_x(x) -> T`** builds a `T` from an `x`, always, rounding to
  the nearest `T` with ties to even: `F64.round_of_nat`,
  `F32.round_of_f64`. A value too large for the float becomes infinity. The prefix marks the rounding, as
  `checked_` marks an operator's checked version, and keeps the source
  beside the argument: `F64.round_of_nat(n)`.
- **`T.from_x(x) -> Result(T, …)`** builds a `T` from an `x` where one
  fits exactly: `U8.from_nat`, `F64.from_nat`. Use it when a value must
  fit. It returns an `Err` that says why, and does not wrap or round.
- **`T.from_utf8(bytes)` is the `T` that the UTF-8 text in `bytes`
  spells:** for `Str` the text itself, for a number the value its digits
  spell, as `Nat.from_utf8` and `U16.from_utf8` read them. It is one
  conversion from one source, the same as `from_str` from a `Str`, and
  `from_str(s)` is `from_utf8(s.to_utf8())`. Program input,
  `host.args!()` and stdin, is bytes, so `from_utf8` is the direct path
  from it to a value. `Str.from_ascii` stays beside `Str.from_utf8` for
  text that must be ASCII.
- **`t.to_x() -> X`** is an `X` from a `t`: `to_nat`, `to_int`. On an
  `X` it returns the value unchanged, as `to_nat` on a `Nat` does. A new
  numeric `to_*` preserves the numeric value.
- **`T.wrap(x)`** is deliberate modular reduction, not clamping, rounding
  or an arbitrary bit mask. It is on the destination, so changing the
  destination changes the modulus and not the spelling. Use `U8.wrap(256)`
  to get `0`, or `U8.from_nat(256)` to get `Err(TooBig)` if it must fit.
- **`to_nat` is an exact natural value,** never a clamp, a rounded
  approximation or an absolute value. `Int` has none, since a negative
  value has no exact natural value.
- **`to_int` is an exact integer value.** `Nat`, `Bool`, `Int` and every
  word have one, and the word types' `wrap` accepts any source that has
  one, so `U8.wrap(-1)` is `255`.
- **`inspect` is not a conversion.** `t.inspect() -> Str` writes the
  value as Faun source writes it, a `Str` in quotes, and is how a value
  prints itself: a splice inserts a `Str` as it is and any other value as
  its `inspect()`. Text in another format is named for the format:
  `Timestamp.to_rfc3339`, `Str.hex` for bytes as hexadecimal digits,
  `message` for an error described in words, or `to_text` where no
  standard names it.

### Parsing a number

Parsing undoes `inspect`. For every value `v` of a number type `T`,
`T.from_str(v.inspect())` is `Ok(v)`, and `T.from_utf8` parses the same
text given as bytes. Every number may also have one `+` before it. An
integer may have leading zeros, and `-0` is the `Int` zero. Digits above
a word's largest value are `Err(TooBig)`. Anything else, such as hex, two
signs, underscores or spaces, is `Err(Malformed)`.

A float's round trip keeps every bit, the sign of zero included.
`Infinity` and `-Infinity` parse as the infinities, and `NaN` as the NaN,
which equals nothing, itself included. A float also accepts the other
common spellings of a decimal number: `E`, a `+` in the exponent, no
point, and digits on one side of the point only.

### A conversion is an interface

A generic function requires a conversion by name, in a `where` clause such
as `where a.from_nat : Nat -> Result(a, e)`, and takes every type that has
one. So a conversion's name is an interface that a type opts into.

- **Offer the checked `from_x` beside an `of_x` that cannot fail.** The two
  are redundant for a caller who knows the type. `from_x` is what generic
  code can require of every type, narrow or not.
- **Offer `round_of_x` at every float whenever any float may round from
  `x`,** so generic code can require `where a.round_of_nat : Nat -> a` of
  either float. `F32` and `F64` both have `round_of_nat`, `round_of_int`,
  `round_of_u32` and `round_of_u64`, though `F64.round_of_u32` is exact. A
  source that is exact at every float, such as `U8` or `U16`, gets only
  `of_x`.
- **A word source needs no checked `from_u*`.** Every word has an exact
  `to_nat`, so a checked conversion from a word is `from_nat(w.to_nat())`,
  which generic code already requires. Nor do `Nat` and `Int` offer an
  exact `of_u*`: every word's `to_nat` and `to_int` already return its
  value. A float has no exact natural, so the floats convert to each other
  in both forms: `F64.of_f32` beside `from_f32`, and `F32.round_of_f64`
  beside `from_f64`.
- **A bound names the conversion that takes every source it should.** A
  word's `wrap` requires `to_int`, which `Int` can offer exactly and
  `to_nat` cannot, so one `wrap` takes an `Int`, a `Nat`, a `Bool` or a
  word, and a type of one's own joins by offering `to_int`. A `wrap_int`
  beside each `wrap` would give one reduction two names, and generic code
  could require only one of them.
- **Where the conversion cannot fail, return an empty error,** `Result(T,
  [])`. The signature then says that it never rejects, as `Int.from_nat`'s
  does.
- **Let each type reject with its own error.** A bound leaves it a
  variable, `Result(a, e)`.
- **`from_nat` is also what a numeral calls.** A numeral where an `Int` or
  a word is expected is the value that type's `from_nat` returns, evaluated
  at compile time ([numbers](../language/values/numbers.md)). Only the prelude's
  integers take a numeral: a `from_nat` on a library's type does not make
  `3` a value of it.

There is no `as_` and no `into_`. Rust distinguishes a borrowed view,
`as_`, a copy, `to_`, and a conversion that takes ownership, `into_`.
Faun's types contain no borrows and its memory reuses what nothing else
references, so the three are one, `to_`.

## Questions, fallbacks and failures

- **A lookup that may find nothing returns a `Result`,** `list.get(i)`, and
  has no twin that takes a fallback. The fallback is `Result`'s,
  `list.get(i).ok_or(0)`, so every lookup has it, and `?`, `|` and `map_ok`
  too, without each collection repeating them.
- **`x_or(fallback)`** returns the value, or the fallback where there is
  none: `ok_or`.
- **`update(key, change)`** changes the value at a key or an index by a
  function, and leaves a container without one unchanged.
  `update_or(key, missing, change)` changes `missing` where there is
  nothing.
- **A write at an index or a key past the end leaves the container
  unchanged,** `list.set(i, x)`, and returns the container, not a `Result`.
  A caller that needs to know checks with `get` or `len` first. There is no
  `checked_set`.
- **`try_x`** is the version of `x` that stops at the first `Err`:
  `try_map`.
- **`checked_x`** is the version of an operator's method that returns an
  `Err` where `x` returns a value that could hide a mistake: `3 - 5` is 0,
  and `3.checked_sub(5)` is `Err(Negative)`.
- **`x_unchecked`** is the version of `x` that skips a check its caller has
  already made, and returns a plain value where `x` returns a `Result`. A
  chess position's `play_unchecked` takes a move from its own
  `legal_moves`, where `play` checks any move. Its doc comment says what
  the caller must guarantee. Faun has no panics, so breaking that returns a
  meaningless value, never a crash. A library offers one only where the
  check costs more than the work it guards, and only beside the checked
  `x`.
- **A failure is a tag named by its cause,** never text: `TooBig`,
  `Missing`. Callers match on it, and two libraries rejecting for one
  reason may share a word.
- **A constant is a value on its type:** `Nat.zero`.

## Operators

An operator is a method, so naming a method `add`, `mul`, `or` and the rest
gives a type the symbol too. Give one only where it has one obvious
meaning. [Operators](../language/forms/operators.md#what-an-operator-should-mean) owns the
conventions and their laws.

`Result`'s `or` is the first `Ok`, closed as `|` is everywhere else. The
fallback to a plain value, which returns another type, is `ok_or`.

## Where names live

A public function belongs in a type's namespace only if it takes or
returns a value of that type, including one inside a `Result`. That test is
a filter: a function that mentions the type still needs a reason to be
there.

The `crc` library exports `crc32(bytes)` as a free function. It takes
`List(U8)` and returns `U32`. `Crc32` is the state for incremental
checksums and is not in that call's signature, so the call is not
`Crc32.crc32(bytes)`.

A library's other functions are exported plainly, `export {encode,
decode}`, and imported by name. Where two libraries export one name, the
importer renames one, `import base64 {encode: base64_encode}`. A library
does not prefix its names, nor declare a type only to contain them. Which
file a type belongs in is in
[modules](../language/forms/modules.md#dividing-a-library).

## Getters and setters

A type exported without its constructors keeps its record's fields in its
module ([records](../language/values/records.md)). A field that callers need is
read through a getter named like it, `count(c) -> c.count`, and called as
`p.count()`. The getter's own `c.count` reads the field, since a dot
without parentheses never calls a method
([methods](../language/forms/methods.md#type-blocks)). A copy with one
field changed is `with_` and the
field's name, `with_count(p, n) -> Permute({count: n, *p})`, which takes
the place of that update outside the module. A getter or a setter is
written only where a caller needs it.

## Prefer composition to combined methods

If a proposed function is two ordinary operations, and the composition
makes the arguments clearer, keep the composition. Write `base.pow(exponent)
% modulus`, not `base.pow_mod(exponent, modulus)`: the compiler fuses the
two. Do not rely on an optimization that does not exist. If the composed
form has an impractical cost, keep the combined operation until the
compiler handles it.

Keep a combined operation when it names a distinct task or promises
something the composition does not. `crc32(bytes)` is the whole-message
checksum, and its caller need not know how incremental state is
represented. `fma(a, b, c)` rounds once, unlike `a * b + c`.

## Documentation

A library's `expect` lines are its examples and its tests. They are run,
so they do not go out of date. Prefer one more `expect` to a sentence of comment.

A public definition's comment is its documentation, and `faun docs` shows
it beside the signature. Its first paragraph is the summary, which search
results and contents lists show; the rest is detail.

- **A function's summary is one sentence that starts with a verb in the
  third person:** Returns, Applies, Combines, Sorts, Parses, Computes,
  Concatenates, Keeps, Counts, Divides. "Applies a function to each
  element." "Returns the number of elements in the list."
- **A value's summary is a noun phrase,** since nothing is called: "The
  empty list, `[]`." The signature shows the difference too, `empty :
  List(a)` against `is_empty : List(a) -> Bool`.
- **Nothing changes in place.** An insert, update or removal returns a
  value: "Returns the map with the key bound to the value, replacing any
  earlier value." Never "new", "modifies" or "in place".
- **A fallible result names the error and when:** "Returns the element at
  an index, or `Err(OutOfRange)` when the index is past the end."
- **Precise terms over filler:** concatenation, adjacent, ascending,
  prefix, stable, element, key. Not "one after another", "simply" or
  "just".
- **No parameter names.** A signature shows only types, so a reader cannot
  see them. Name each by its role: the list, the function, the test, the
  separator, the key.
- **Order only where the result shows it:** a fold from the left, the
  first match, ties that keep their order. Pure code may be evaluated in
  any order, so never promise the order a function is called in.
- **Detail is present-tense facts:** edge cases (empty, zero, ties,
  rounding, out of range), then "See also `sort_on`."
- **Say what a function returns, not how it runs.** No running time,
  algorithm, copying or sharing: the compiler chooses how a value is laid
  out and may compile a call into something else, so such a claim is often
  untrue. A fact a program can observe stays, such as a sort being stable
  or an element that must not be copied, like an open file, being taken
  from a list.
- **A note for maintainers goes below the signature,** before the
  clauses, where the summary and detail do not show it: how the clauses
  work, or what the compiler recognizes in them.
- **Faun's documentation stands on its own.** Never describe a definition
  by another language's name for it.
- **Examples are `expect` lines,** not prose. Give typical use and each
  edge case the detail names.

A diagnostic describes the language as it is, never its history. It says
what to write now, not what a name was before.

A library's README says what the library is for and why it is shaped as
it is. Keep API listings, usage examples and measurements out of it: the
`expect` lines are those.

## What the language promises

The language promises nothing about running time, memory use or
complexity. It promises meaning: `&` and `|` skip their right side, which
decides whether an effect runs and whether a recursion ends, and a call in
tail position replaces its caller, which decides whether a recursion of any
depth runs ([computation](../language/computation.md)). So a library
offers no second spelling of a function only to promise speed, and its
docs make no claim about cost.

## Settled decisions

Each entry is a decision that was tried the other way, and why that was
undone. Do not reopen one without new evidence.

- **No loops; walks are recursion and folds.** One way to iterate.
  `for`, `while`, `continue` and `break` were added from 2026-10-04 to
  10-14 and removed on 11-10: recursion wrote the same programs as short,
  read better wherever a walk destructures, and loops cost six keywords
  and some 1,700 lines of name resolution
  ([iteration](../language/iteration.md)).
- **No `fold_until`.** A fold stops early where the compiler can make it,
  and nothing promises that it does. `List.fold_until`, added 2026-11-10
  with the removal of loops, was a second way to fold whose only advantage
  was that promise. It was removed on 12-18.
- **No `Str.slice`.** A position in text does not say whether it counts
  bytes, scalars or graphemes. `Str.slice`, added 2026-11-11, counted
  bytes without saying so, and its fallback to empty text hid a bug in an
  example. It was removed on 11-26. Split at a separator, drop a known
  prefix, or work on `to_utf8`'s bytes
  ([strings](../language/values/strings.md#why-is-there-no-positional-slice)).
- **`return` is never a condition's result.** An early return has one
  spelling, at the start of a line, so no value hides control flow. A
  value's `if` gained `return` on 2026-12-07, and it was removed with the
  arm's form on 12-08: nothing but the examples showing it used it
  ([pattern matching](../language/forms/pattern-matching.md#why-is-return-not-a-conditions-result)).
- **A value's text as source is `inspect`, not `to_str`.** `t.to_t()`
  returns its receiver unchanged, and `Str.to_str` quoted it from
  2026-11-05. It was renamed on 12-18, and a `to_str` that wrote a format
  was named for the format.
- **`Nat` and `Int` have no `of_u*`.** A word's `to_nat` and `to_int`
  already return its value. `Nat.of_u8` through `of_u64` were added on
  2026-12-15 and `Int`'s on 12-16, and both were removed on 12-18 as
  duplicates.
- **Reading names nothing; building a value names its type.** `p.count`
  reads through a wrapper, and an update of one is written inside its
  constructor, `Permute({count: n, *p})`. Braces always mean a record, and
  a constructor reads as a function call, so no form builds a declared
  type with braces alone. Until 2026-12-17, `{count: n, *p}` on a wrapper
  `p` took the constructor off silently, a conversion the language makes
  nowhere else, and from 12-14 an update of a lambda's parameter did it
  too. On 12-17 it became an error, and on 12-18 the constructor's update
  came to copy the wrapper
  ([records](../language/values/records.md#why-does-an-update-of-a-wrapper-name-its-constructor)).
- **A builder names its function before `.{`.** `Match.sequence.{…}`
  combines the fields in the order written, and is calls of the function,
  so any name and any spelling of its signature works. Until 2026-12-19 a
  call of one record to a function whose written signature had a pairing's
  shape was a builder, of any record, combined in name order: a command
  line's help listed options by name, a signature written through an alias
  built nothing, and a call missing two arguments was reported as a builder
  ([records](../language/values/records.md#why-does-a-builder-name-its-function)).
- **A field read never falls back to a method.** `p.count` reads a field
  and `p.count()` calls a method, so spelling decides. Until 2026-12-16 a
  read with no field called a method of one parameter, and for part of
  that day a method won over a field of its name.
- **Std's docs state no costs.** The compiler chooses how a value is laid
  out and may compile a call into something else, so claims of running
  time, algorithm, copying or sharing were often untrue. They were removed
  on 2026-12-17 ([documentation](#documentation)).
- **The command line is the effect `host.args!()`.** Whatever comes from
  outside the program comes through an effect, and a field holds only a
  capability. The arguments were a method, `host.args()`, then on
  2026-12-17 briefly a field that `start!` built before `main!`, so the
  routines reading them passed for pure. The same day they became an
  effect ([host effects](../language/host-effects.md)).
- **Effects and `?` share one placement rule.** Each may stand anywhere in
  an expression except where it might be skipped: the right of `&` or `|`,
  and a guard. Until 2026-12-18 an effect stood only at the top of a line,
  a second rule for one question
  ([effects](../language/forms/effects.md)).
- **A conversion's name says what it does to the value.** `of_` is exact,
  `round_of_` rounds, `from_` checks, `wrap` reduces and `to_` keeps the
  value ([conversions](#conversions)). Each rule replaced a name that hid
  a loss: `U8.of_nat` wrapped until 2026-12-15, the floats' `of_nat`
  rounded until 12-16, and on 12-18 `Duration.to_secs` rounded and
  `Timestamp.unix_secs` floored. Both were removed.
  `Nat.from_utf8` stays beside `Str.from_utf8`: each returns what the
  UTF-8 text in its bytes spells, a number's value or the text itself, so
  the name means one thing. The numbers' `from_utf8` was removed on
  2026-12-18 as reading digits where `Str.from_utf8` decodes text, and
  restored the same day, since program input is bytes and a number read
  from it otherwise took two conversions.
  `Map.of_list` stays an `of_`: it inserts each pair in order, so a later
  value for a key replaces an earlier one, as `insert` does, and nothing
  about that is a loss the name hides (decided 2026-12-18).

## Open questions

- **Whether `Str.is_ascii` and `Str.is_utf8` should remain** beside
  `Str.from_ascii(bytes).is_ok()`. Compare the generated code size of both
  forms on small targets such as the 6502 first.

## History

- **2026-12-16:** this note was the style guide for the compiler's Rust as
  well as Faun. The Rust rules were dropped, its rules for commits moved
  to `AGENTS.md`, and the language note Naming, briefly Libraries, joined
  it, so it covers Faun code only.
- **2026-12-16:** the integer-to-float conversions that can round were
  `F32.of_nat`, `of_int`, `of_u32` and `of_u64`, and `F64.of_nat`,
  `of_int` and `of_u64`, so an `of_` could round. They became
  `round_of_*`, offered at both floats for every source either may round,
  and `of_` became exact.
- **2026-12-16:** a word's `wrap` required `to_nat`, which `Int` cannot
  offer. It requires `to_int`, which `Nat`, `Bool`, `Int` and every word
  offer, so `U8.wrap(-1)` is `255`.
- **2026-12-16:** a getter named like its field was called as `p.count`
  as well as `p.count()`, and returned that field and nothing else, since
  it answered `p.count` in the field's place. `p.count` came to read only
  the field.
- **2026-12-18:** `to_str` was a conversion, and `Str.to_str` quoted its
  receiver, so `t.to_t()` did not return every value unchanged. It became
  `inspect`, the value as source writes it, as Roc and Gleam name it;
  every language with one method for a value's text quotes strings in it.
  A `to_str` that wrote a format of its own was renamed for it:
  `Timestamp.to_rfc3339`, and `to_text` for `Duration` and `Ip`, whose
  text no standard names.
- **2026-12-18:** `Nat` and `Int` had `of_u8` through `of_u64`, each a
  duplicate of the word's own `to_nat` or `to_int`. They were removed.
- **2026-12-18:** `Nat`, `Int` and the words' `from_utf8` were removed,
  so a number in the program's input was read as
  `Str.from_ascii(bytes).and_then(Nat.from_str)`. They were restored the
  same day, with the rule that `T.from_utf8(bytes)` is the `T` the UTF-8
  text in `bytes` spells, for a number as for `Str`.
- **2026-12-19:** a number's text could not begin with `+`, and the
  floats had no `from_utf8`. Every number's `from_str` and `from_utf8`
  came to accept one `+` before it, as a float's exponent already did,
  and `F32.from_utf8` and `F64.from_utf8` were added, so every number
  type reads its value from bytes.
