# Style

How code in this repository is designed and written. It applies to the
compiler's Rust, the standard library's Faun, and everything written about
them: comments, error messages, test names and commits.

The repository changes fast. Code that explains itself survives that.
Comments, long docs and clever names do not.

## What matters most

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

## Types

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

## Interfaces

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

## Data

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

## Names

**Types are nouns, functions are verb phrases.** `Allocation`,
`allocate`. A function that answers yes or no starts with `is_`, `has_` or
`can_`.

**Follow Rust's conversion names.** `from_` and `into_` convert, `to_`
copies or computes, `as_` borrows a view, `try_` may fail.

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

## Comments

**The default is no comment.** Before writing one, try in this order: a
better name, a smaller function, a type.

**Never comment what the code does or how.** That is the code's job. A
comment that says it will be wrong after the next change.

A comment earns its place only when it says something the code cannot:

- **Why.** The reason for a choice, the alternative that was tried, the
  measurement that decided it.
- **A rule the types do not enforce.** "Sorted by block, then by point."
  First try to make a type enforce it.
- **A reference.** The paper, the algorithm's name, the ABI section.

Where they go:

- **Private items** (anything not `pub`): no comment, unless it gives one
  of the three things above.
- **Public items**: one line, and only where the name and type leave
  something unsaid. The linter asks for `# Errors` and `# Panics` on
  public functions; give each one line.
- **A module**: a header of at most ten lines that says what it is for,
  where to enter it, and the design reasons a reader needs first.
- **Tests**: none, unless an expected value needs a reason.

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

## Functions

- One job. If the name needs "and", it is two functions.
- Short enough to read at once. The linter flags a function over 40
  lines. Split it. Do not switch the lint off.
- Return early. Handle the unusual case first and leave.
- Compute and return. Keep mutation inside a module's private state.

## Files and modules

- One idea to a file. When a file has two reasons to change, it is two
  files. Past about a thousand lines, look for the second reason.
- A module's public items sit at the top, in the order a reader needs
  them. Helpers follow.
- Tests live beside the code they test, in a `tests` module or a
  `_tests.rs` file.

## Tests

- Name a test for the behaviour it checks, in a few words:
  `spills_value_read_furthest_ahead`. The scenario, if it needs saying,
  is one line of doc comment.
- A test builds its input, runs one thing and checks the result. Shared
  setup is a function with a name.
- Many cases of one behaviour are a table, not many functions.
- A program the compiler must reject goes in `crates/cli/tests/refused`,
  with the message it must give beside it. One it must warn of goes in
  `crates/cli/tests/warned`.

## Error messages

A compiler error says what is wrong with the reader's code and what to
type instead. `docs/compiler/diagnostics.md` has the rules and examples.

## Faun source

The standard library follows `docs/language/forms/naming.md` for names. Its
`expect` lines are its examples and its tests. They are run, so they do
not go out of date. Prefer one more `expect` to a sentence of comment.

### Documentation comments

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

## Commits and pull requests

- The subject is an instruction in about 70 characters: "Split register
  allocation into liveness and assignment". Reasons go in the body.
- One kind of change to a commit. A rename, a restructuring and a
  behaviour change are three commits.
- A refactor must not change what the compiler produces. `just eval::compare`
  should report every program identical.

## When you touch a file

Leave it closer to this guide than you found it:

1. Rename what uses the old vocabulary.
2. Replace tuple parameters and tuple-typed fields with named types.
3. Delete comments that restate the code. Rewrite the ones worth keeping.
4. Make private what nothing outside uses.

Keep these separate from the change you came to make, as their own
commits.
