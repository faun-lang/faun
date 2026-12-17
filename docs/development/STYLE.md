# Style

This note owns how code in this repository is designed and written: the
compiler's Rust, Faun code such as the standard library and the example
libraries, and everything written about them: comments, error messages,
test names and commits. General rules come first, then the rules for Rust,
then the rules for Faun and its libraries. Where the languages differ, as
in how a conversion is named, the part for each says which rule applies.

The repository changes fast. Code that explains itself survives that.
Comments, long docs and clever names do not.

## General

### What matters most

1. **Let types do the work.** If a mistake can be made impossible with a
   type, do that before writing a check, a comment or a test for it.
2. **Keep the surface small.** A module is a few types and one or two
   functions. Everything else is private.
3. **Simple in, simple out.** Spend the effort on what a function takes
   and returns. A good signature hides the complexity behind it.
4. **Fast data behind a good name.** Use the efficient representation, and
   wrap it in a type named for what it means, not how it is stored.
5. **Write few comments.** Fix the name or the type first. Keep a comment
   only for what the code cannot say: why.
6. **Use the words every programmer knows.** Returns, passes, evaluates,
   consumes. Not a vocabulary of our own.

### Names

**Types are nouns, functions are verb phrases.** `Allocation`,
`allocate`. A function that returns a property of its argument is named
for it, `len`, without a `get_` prefix. A function that answers yes or no
starts with `is_`, `has_` or `can_`.

Conversions are named differently in each language: Rust code follows
[Rust's names](#rust-names), and Faun code follows
[its own](#conversions).

**A name is long enough that no comment is needed, and no longer.**
`slots_per_frame`, not `n`, and not
`the_number_of_slots_each_frame_is_given`.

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

### Comments

**The default is no comment.** Before writing one, try in this order: a
better name, a smaller function, a type. A public Faun definition is the
exception: its comment is its [documentation](#documentation).

**Never comment what the code does or how.** That is the code's job. A
comment that says it will be wrong after the next change.

A comment earns its place only when it says something the code cannot:

- **Why.** The reason for a choice, the alternative that was tried, the
  measurement that decided it.
- **A rule the types do not enforce.** "Sorted by block, then by point."
  First try to make a type enforce it.
- **A reference.** The paper, the algorithm's name, the ABI section.

Keep a comment short: three lines at most outside a module header. If a
reason needs more, it belongs in a note under `docs/`, with a one-line
pointer.

**When in doubt, delete.** The history keeps the old text. A comment that
is out of date is a bug, so when code changes, the comments beside it are
changed or deleted in the same commit.

Delete on sight a comment that:

- **Restates the code or the signature.** `/// The number of values.`
  above `value_count: usize`.
- **Tells history.** "Previously", "now", "no longer". That belongs in
  the commit message.
- **Narrates.** "First we …, then we …". The code is in that order.

**When a comment is kept, write it plainly.** Full sentences with a
subject and a verb. One fact to a sentence. No chains of possessives. The
standard words above.

### Commits and pull requests

- The subject is an instruction in about 70 characters: "Split register
  allocation into liveness and assignment". Reasons go in the body.
- One kind of change to a commit. A rename, a restructuring and a
  behaviour change are three commits.
- A refactor must not change what the compiler produces. `just eval::compare`
  should report every program identical.

### When you touch a file

Leave it closer to this guide than you found it:

1. Rename what uses the old vocabulary.
2. Replace tuple parameters and tuple-typed fields with named types.
3. Delete comments that restate the code. Rewrite the ones worth keeping.
4. Make private what nothing outside uses.

Keep these separate from the change you came to make, as their own
commits.

## Rust

### Types

**Make the wrong state unrepresentable.** Two booleans that are never both
true are an enum. A value that is sometimes absent and sometimes checked
is two types, one for each side of the check.

**Convert at the edge.** Turn loose input into a precise type once, where
it enters, and pass the precise type on. Code past that point does not
check again.

**Give each kind of number its own type.** An index into blocks and an
index into values are different types (`index!(pub BlockId)`), so they
cannot be swapped. The same goes for sizes, offsets and counts that must
not mix.

**Name the parts.** Use a struct with named fields, not a tuple, as soon
as a value has more than two parts or leaves the function that made it.

```rust
// No: what is the second `Option`?
ifs: Vec<(Vec<ValueId>, Option<Label>, Option<Aim>)>,

// Yes
ifs: Vec<OpenIf>,

struct OpenIf {
    results: Vec<ValueId>,
    end: Option<Label>,
    aim: Option<Aim>,
}
```

**Use an enum, not a `bool`, for a choice.** `disagreeing(name, resource,
0, true)` cannot be read at the call site. `Disagreement::Partial` can.

**Keep fields private where a type has a rule to keep.** Build it through
a function that enforces the rule, and no caller can break it.

### Interfaces

**One way in.** A pass or a subsystem is entered through one function
that takes a value and returns a value: `rotate(program) -> Program`,
`allocate(code) -> Result<Allocation, Error>`. The struct that carries
its working state is private.

**Parameters.** At most about five. No tuple parameters: `(module, span):
(ModuleId, Span)` is two parameters hidden from the linter. If values
travel together, they are a type.

```rust
// No
fn natural_numeral(
    &mut self,
    module: ModuleId,
    span: Span,
    (magnitude, negative, character): (BigUint, bool, bool),
    ty: Type,
) -> Result<Expr, Refusal>

// Yes
fn natural_numeral(&mut self, at: Site, numeral: &Numeral, ty: Type)
    -> Result<Expr, Error>
```

**Return values.** Return the result. Do not fill in a `&mut Vec` the
caller passed, except inside a module's private working state.

**Take the least.** Borrow what is only read. Take a slice, not a `Vec`.
Take the one field needed, not the whole context.

**Errors.** One error type per crate. A function that can fail on user
input returns `Result`. A panic means the compiler has a bug, and its
message says which rule was broken.

**Visibility.** Private by default, `pub(crate)` when another module needs
it, `pub` only for what another crate calls.

**Public interfaces are not frozen.** Every crate here is internal, so a
public name, type or signature changes whenever a better one exists. Update
the callers in the same commit.

### Data

**Choose the representation for speed, then hide it.** Dense ids indexing
flat vectors, bit sets, interned values, arenas and sorted small vectors
are all good. None of them should be visible to callers.

**Name the type for its meaning.** `LiveSet`, not `SortedIds`. A caller
asks `live.contains(value)`. It does not index a vector or test a bit.

**Give it only the operations its users need.** A table that is built
once and then read has a builder and read methods, not `push` and
`get_mut`.

**Say what it costs where that is the point.** A type chosen so that a
lookup is constant time may say so in one line. That is a why.

### Rust names

**Follow Rust's conversion names.** `from_` and `into_` convert, `to_`
copies or computes, `as_` borrows a view, `try_` may fail. These are for
Rust only: Faun has no `as_` or `into_`, and its `from_` may fail
([conversions](#conversions)).

### Where comments go

- **Private items** (anything not `pub`): no comment, unless it gives a
  why, a rule or a reference ([comments](#comments)).
- **Public items**: one line, and only where the name and type leave
  something unsaid. The linter asks for `# Errors` and `# Panics` on
  public functions; give each one line.
- **A module**: a header of at most ten lines that says what it is for,
  where to enter it, and the design reasons a reader needs first.
- **Tests**: none, unless an expected value needs a reason.

### Functions

- One job. If the name needs "and", it is two functions.
- Short enough to read at once. The linter flags a function over 40
  lines. Split it. Do not switch the lint off.
- Return early. Handle the unusual case first and leave.
- Compute and return. Keep mutation inside a module's private state.

### Files and modules

- One idea to a file. When a file has two reasons to change, it is two
  files. Past about a thousand lines, look for the second reason.
- A module's public items sit at the top, in the order a reader needs
  them. Helpers follow.
- Tests live beside the code they test, in a `tests` module or a
  `_tests.rs` file.

### Tests

- Name a test for the behaviour it checks, in a few words:
  `spills_value_read_furthest_ahead`. The scenario, if it needs saying,
  is one line of doc comment.
- A test builds its input, runs one thing and checks the result. Shared
  setup is a function with a name.
- Many cases of one behaviour are a table, not many functions.
- A program the compiler must reject goes in `crates/cli/tests/refused`,
  with the message it must give beside it. One it must warn of goes in
  `crates/cli/tests/warned`.

### Error messages

A compiler error says what is wrong with the reader's code and what to
type instead. `docs/compiler/diagnostics.md` has the rules and examples.

## Faun

These rules cover Faun code, the standard library and the example
libraries included: how a library shapes what it offers, names it and
documents it. Rust's
[API guidelines](https://rust-lang.github.io/api-guidelines/naming.html)
are the nearest counterpart. Where Faun differs, this part says why.

### Conversions

Name a conversion by the source or destination type, unless the caller is
choosing a particular way to lose information:

- **`T.of_x(x) -> T`** builds a `T` from an `x`, exactly and always:
  `Int.of_nat`, `F64.of_u32`. The one exception is a float's `of_decimal`,
  the hook a numeral with a point calls, which rounds as the numeral does
  ([floats](../language/values/floats.md)).
- **`T.round_of_x(x) -> T`** builds a `T` from an `x`, always, rounding to
  the nearest `T` with ties to even: `F64.round_of_nat`. A value too large
  for the float becomes infinity. The prefix marks the rounding, as
  `checked_` marks an operator's checked version, and keeps the source
  beside the argument: `F64.round_of_nat(n)`.
- **`T.from_x(x) -> Result(T, …)`** builds a `T` from an `x` where one
  fits exactly: `U8.from_nat`, `F64.from_nat`. Use it when a value must
  fit. It returns an `Err` that says why, and does not wrap or round.
- **`t.to_x() -> X`** is an `X` from a `t`: `to_str`, `to_nat`. A new
  numeric `to_*` preserves the numeric value.
- **`T.wrap(x)`** is deliberate modular reduction, not clamping, rounding
  or an arbitrary bit mask. It is on the destination, so changing the
  destination changes the modulus and not the spelling. Use `U8.wrap(256)`
  to get `0`, or `U8.from_nat(256)` to get `Err(TooBig)` if it must fit.
- **`to_nat` is an exact natural value,** never a clamp, a rounded
  approximation or an absolute value. The word types' `wrap` accepts any
  source that has one. `Int` has none, since a negative value has no exact
  natural value.
- **`to_str` is also how a value prints itself.** A string's splice calls
  it.

#### A conversion is an interface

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

### Questions, fallbacks and failures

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

### Operators

An operator is a method, so naming a method `add`, `mul`, `or` and the rest
gives a type the symbol too. Give one only where it has one obvious
meaning. [Operators](../language/forms/operators.md#what-an-operator-should-mean) owns the
conventions and their laws.

`Result`'s `or` is the first `Ok`, closed as `|` is everywhere else. The
fallback to a plain value, which returns another type, is `ok_or`.

### Where names live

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

### Getters and setters

A type exported without its constructors keeps its record's fields in its
module ([records](../language/values/records.md)). A field that callers need is
read through a getter named like it, `count(Counter(r)) -> r.count`, called
as `p.count()` or `p.count`. A method named like a field answers `p.count`
in place of the field ([methods](../language/forms/methods.md#type-blocks)), so it returns
that field and nothing else. Anything computed from the fields takes
another name. A copy with one field changed is `with_` and the
field's name, `with_count(p, n) -> Permute({count: n, *p})`, which takes
the place of the update `{count: n, *p}` outside the module. A getter or a
setter is written only where a caller needs it.

### Prefer composition to combined methods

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

### Documentation

A library's `expect` lines are its examples and its tests. They are run,
so they do not go out of date. Prefer one more `expect` to a sentence of comment.

A public definition's comment is its documentation, and `faun docs` shows
it beside the signature. Its first paragraph is the summary, which search
results and contents lists show; the rest is detail.

- **The summary is one sentence that starts with a verb in the third
  person:** Returns, Applies, Combines, Sorts, Parses, Computes,
  Concatenates, Keeps, Counts, Divides. "Applies a function to each
  element." "Returns the number of elements."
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
  rounding, out of range), then cost where it matters ("Takes time
  proportional to the list's length."), then "See also `sort_on`."
- **Examples are `expect` lines,** not prose. Give typical use and each
  edge case the detail names.

A library's README says what the library is for and why it is shaped as
it is. Keep API listings, usage examples and measurements out of it: the
`expect` lines are those.

## Open questions

- **Whether `Str.is_ascii` and `Str.is_utf8` should remain** beside
  `Str.from_ascii(bytes).is_ok()`. Compare the generated code size of both
  forms on small targets such as the 6502 first.

## History

- **2026-12-16:** the rules for Faun libraries were the language note
  Naming, then Libraries. They joined this note, with the rules for
  documentation comments, so one note covers how code here is written.
- **2026-12-16:** the integer-to-float conversions that can round were
  `F32.of_nat`, `of_int`, `of_u32` and `of_u64`, and `F64.of_nat`,
  `of_int` and `of_u64`, so an `of_` could round. They became
  `round_of_*`, offered at both floats for every source either may round,
  and `of_` became exact.
