# Style

How Faun code is written, the standard library and the example libraries
first.

1. **Let types do the work.** Make a mistake impossible with a type before
   writing a check, a comment or a test for it.
2. **Keep the surface small.** Export what callers need.
3. **Simple in, simple out.** A good signature hides the work behind it.
4. **Fast data behind a good name.** Name a type for what it means, not
   how it is stored.
5. **Write few comments.** Fix the name or the type first.
6. **Use the words every programmer knows.**
7. **Write the natural way.** Where the natural spelling runs slowly, the
   compiler has a bug to fix. A workaround in a library hides the bug from
   every measurement.

## Names

**Types are nouns, functions are verb phrases.** `Allocation`, `allocate`.
A property is named for itself, `len`, without `get_`. A question starts
with `is_`, `has_` or `can_`.

**A name is long enough that no comment is needed, and no longer.**
`slots_per_frame`, not `n`.

**Write whole words.** `count`, not `cnt`. The few abbreviations std has,
`Str`, `len`, `cmp` and `dbg`, stay because they are typed constantly.

**Use standard words**, in names and in prose:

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
| iterate, repeat          | go round        |
| continue                 | go on           |

Much existing code uses the right-hand column. Rename what you touch.
Faun's own terms, such as clause, tag, row, effect, guard and arm, keep
their names, and so do a subject's, such as spill and dominator.

## Comments

The default is no comment. A public definition's comment is its
[documentation](#documentation). Any other earns its place only by saying
what the code cannot:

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
| `T.from_x(x)`       | a `Result`, whose `Err` says why it does not fit      | `U8.from_nat`, `Nat.from_str`     |
| `T.wrap(x)`         | the value modulo the destination's size               | `U8.wrap(256)` is `0`             |
| `t.to_x()`          | an `X` of the same value; on an `X`, the value itself | `to_nat`, `to_int`                |
| `t.inspect()`       | the value as Faun source writes it                    | a `Str` in quotes                 |
| `t.to_rfc3339()`, … | text in a format, named for the format                | `Str.hex`, `message` for an error |

- **`of_decimal` is the one `of_` that rounds.** It is what a numeral with
  a point calls.
- **`T.from_utf8(bytes)` is the `T` that UTF-8 text spells:** for `Str` the
  text, for a number its value. Program input is bytes, so this is the
  direct path from input to a value.
- **Parsing undoes `inspect`:** `T.from_str(v.inspect())` is `Ok(v)` for
  every number. One leading `+` is accepted. Digits past a word's largest
  value are `Err(TooBig)`, and anything else is `Err(Malformed)`.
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
- **A write past the end leaves the container unchanged** and returns the
  container: `list.set(i, x)`.
- **`update(key, change)`** changes a value by a function.
  `update_or(key, missing, change)` changes `missing` where there is none.
- **`try_x`** is `x` that stops at the first `Err`: `try_map`.
- **`checked_x`** returns an `Err` where `x` returns a value that could hide
  a mistake: `3 - 5` is `0`, `3.checked_sub(5)` is `Err(Negative)`.
- **`x_unchecked`** skips a check its caller has made. Its documentation
  says what the caller must guarantee. Offer one only where the check costs
  more than the work it guards.
- **A failure is a tag named by its cause,** `TooBig`, never text.

## The shape of a library

- **A module mainly contains one type,** its methods and what serves only
  it. The root module exports the public surface.
- **A function goes in a type's block only if it takes or returns that
  type.** Others are exported plainly: `crc32(bytes)`, not
  `Crc32.crc32(bytes)`. Do not prefix names. An importer can rename.
- **A sealed type's field is read through a getter of its name,**
  `count(c) -> c.count`, and changed through `with_count(c, n)`. Write one
  only where a caller needs it.
- **Prefer composition to a combined method.** `base.pow(e) % m`, not
  `pow_mod`. Keep a combined operation that names a distinct task, or
  promises what the composition does not: `fma(a, b, c)` rounds once.
- **Define an operator only where it has one obvious meaning**
  ([operators](language/functions.md#operators)).
- **Offer no second spelling for speed.** The language promises nothing
  about running time.

## Documentation

`faun docs` shows the comment directly above a public definition. Its first
paragraph is the summary. The `expect` lines directly beneath are the
examples, and are run. Prefer one more `expect` to a sentence.

- **A function's summary starts with a verb:** "Returns the number of
  elements in the list." A value's is a noun phrase: "The empty list."
- **Nothing changes in place.** An insert "returns the map with the key
  bound to the value". Never "new" or "modifies".
- **Name the error and when:** "or `Err(OutOfBounds)` when the index is
  past the end."
- **Name parameters by role,** since a signature shows only types.
- **Say what is returned, not how.** No running time, algorithm or copying:
  the compiler chooses, so such a claim is often untrue. Keep what a program
  can observe, such as a stable sort.
- **Then the edge cases:** empty, zero, ties, rounding, out of range.
- **A note for maintainers goes below the signature.**
- **Stand alone.** Describe Faun as it is, not its history, nor by another
  language's name for a thing.

A library's README says what it is for and why it has its shape. API lists,
examples and measurements stay out of it.
