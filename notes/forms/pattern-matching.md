# Pattern matching

This note owns taking values apart: the patterns themselves, where they
stand, the conditions that choose a result, the `is` test and its arms, the
leaving lines that go with them, what the compiler checks a group of clauses
or arms to cover, and how a name in a pattern binds, with the blocks those
lines and names live in. The long
exploration that led here, with the designs weighed and the superseded
`when` draft, is [pattern matching, the domain](pattern-matching-domain.md);
why there are no loops is [iteration's](../iteration.md).

## Where a pattern stands

- **A clause's parameters,** before `->` and a body, or before
  [conditions](#conditions). Where the patterns fail, or no condition holds,
  the next clause is tried.
- **A test,** `value is pattern`, a `Bool`, and **arms,** `value is ( … )`,
  which answer by the first arm that matches.
- **A binding and a lambda's parameters.** These cannot fail, so their
  pattern must match whatever it is passed: names, records, tuples, and the
  constructor of a type that has no other.

```ruby
describe : Result(Nat, [Missing]) -> Str
describe(Ok(v))
  if v > 100 then "large"
  else "small"
describe(Err(Missing)) -> "missing"
```

## What a pattern may be

| Form               | Example                  | Notes                      |
| ------------------ | ------------------------ | -------------------------- |
| Name, wildcard     | `x`, `_`                 | a name always binds        |
| Constructor        | `Ok(v)`, `Order.Lt`      | qualified where ambiguous  |
| Numeral, character | `0`, `-1`, `'a'`         | a test but on `Nat`, `Int` |
| String             | `"get"`                  | a test                     |
| Range              | `0..9`, `_..-1`          | inclusive; a test          |
| List               | `[a, b, *rest]`, `[]`    | the rest may go unnamed    |
| List's end         | `[*init, last]`          | clauses only               |
| Record, tuple      | `{x, y: p, *}`, `(a, b)` | `*` leaves other fields    |
| Alternatives       | `Circle(n) \| Square(n)` | same names, same types     |
| Whole and parts    | `right is [y, *_]`       | binds the whole as `right` |
| Equal to a name    | `Ok(==n)`, `[a, ==a]`    | a part, outside any `\|`   |

The ranges are described in full in the standard README's Ranges section.

## Conditions

A choice between results is written one way: `if`, a condition, and its
result, as many as there are, then `else` and what is left. Conditions are
tried in order, and the first that holds decides. The same lines are a
value, a clause's guards or an arm's:

```ruby
value(n) -> (
  size =
    if n > 10 then "big"
    if n > 3 then "medium"
    else "small"
  size
)

clause(n)
  if n > 10 then "big"
  if n > 3 then "medium"
  else "small"

arm(r) -> r is (
  Ok(n) if n > 10 then "big"
    if n > 3 then "medium"
    else "small"
  Err(_) then "none"
)
```

- **A value needs its `else`.** A clause or an arm may leave it out, and
  where no condition holds the next case is tried.
- **A result follows `then`,** or `return`, which leaves the function. An
  `if` may return early where it is a line's whole value, as an arm may, and
  not inside a larger expression. A clause's result is the function's
  already, so a clause has no `return`.
- **An `if` needs parentheses** as a condition, or straight after `then` or
  `return`: `then (if a then b else c)`. There is no `else if`: the `else`
  is left out.
- **An arm's first condition is on its pattern's line.** The rest may be
  below it. Elsewhere line breaks and indentation mean nothing.
- **What a condition binds** is seen by its own result, and by no other.

Layout is for a formatter. Until there is one: one condition stays on a
line where it fits, and two or more have a line each. Where clauses next to
each other have the same head, the head is written once, unless a short case
comes before a long block, which is easier to read as a clause of its own.
A clause that chooses between two short values is `f(n) -> if c then a else
b`.

## Tests and arms

`value is pattern` returns whether the value has the pattern's shape. What
it binds is seen only where the test is known to have held: along the rest
of an `&` chain, in the `then` of an `if`, in a clause's body from its
guard, and on the lines below an `else` line. Past `|`, a name both sides
bind is seen; one only a side binds, or one under `!`, is not, and a use
there is rejected, naming what hid it.

```ruby
doubled(r) -> if r is Ok(v) & v < 100 then v * 2 else 0
```

Alternatives after `is` are parenthesized, `x is (A | B)`, since `|` is
also the `Bool` or. Several values are tested at once as a tuple, `(a, b)
is (Ok(x), Ok(y))`; a chain, `x is Ok(y) & f(y) is Ok(z)`, is for a test
reading what an earlier one bound. A test is neither chained nor compared:
`a is P is Q` and `x is 3 == y` are rejected, saying to join with `&` or to
parenthesize. `?` on the right of `&` or `|` is rejected, since that side may
not be evaluated.

Arms answer by the first arm whose pattern matches and, if it has
[conditions](#conditions), one of which holds. An arm's names are seen by its
conditions and its results, and the arms answer one type. An arm's value follows `then`, or a leave stands
in its place, `P return value`, adding nothing to the arms' type. An arm
may leave only where its `is` is a line's value, a binding's or a body's
answer; inside an operand or an argument it is rejected. Arms on a line of
their own answer `{}`, so each arm that continues must answer `{}`.

```ruby
area(shape) -> shape is (
  Circle(r) then 3 * r * r
  Rect(w, h) then w * h
  Dot then 0
)
```

Clauses suit a body that is the dispatch; arms suit a value evaluated
partway through one; the ternary suits a choice of two values. Which to
write where is a [lint's](../lints.md) concern, not the compiler's.

## Blocks

A body of more than one line is a block: its lines in parentheses,
bindings and effect calls, then the result. A body of one expression needs
none. A block stands wherever an expression does, with no rule of its own:
a clause's or a lambda's body, an argument, a binding's value, a guard, an
`expect`, a `return`'s value. After `(` and one expression, the next token
says which it is: `=` a binding, `,` a tuple, `)` a grouping, a line end the
next line of a block.

```ruby ignore
edges.fold(state, |inner, edge| (
  target = edge.target
  discover(target, inner)
))
```

A block's bindings are seen by its later lines and its answer, and nowhere
else, so a nested block's names leave with it. Its value is its last line,
or `{}` where that line is a binding or a leaving line. A line that is
neither a binding nor the last must be an [effect](effects.md) call; a value
evaluated and thrown away is rejected. `?` and `return` answer from the
clause or lambda the block is in, not from the block: a block is not a
function.

## Leaving lines

A block's line `condition else return value` continues where the condition
holds, its names seen below, and leaves the clause where it fails. A line
`if condition return value` leaves where the condition holds. Besides these
lines, `return` stands only as the result of an `if` or an arm that is a
line's whole value, so every way out of a body is a `return` or a `?` that
no larger expression hides. In an `if` line, what the condition binds is seen by the leave
alone, `if r is Err(e) return Err(e)`, since below the line it failed. A
line `r is Ok(v)` missing its `else` throws a `Bool` away and is rejected.
`return`'s value may be a block doing its effects first, and the condition
may test what an effect returned (see [effects](effects.md)).

```ruby
first_over(xs, k) -> (
  if k == 0 return 0
  xs is [x, *_] else return 0
  x / k
)
```

## Coverage

A definition's clauses, and the arms of an `is`, must cover every value
they destructure. A clause or arm with a guard covers nothing, since the
guard may fail; so does any pattern that is a test of equality or order:
a range, a string, a numeral of anything but `Nat` or `Int`, and
`==name`. A list's end that tests its elements, `[*rest, Leave(n)]`,
covers where every list pattern beside it reads the same from the end, as
`[]`, `[a, b]` and `[*_, x]` do: those are judged as the list turned round.
Beside a front that tests, `[Enter(n), *rest]`, it covers nothing. Missing
cases are rejected with examples of them: the first three, and how many more
there are. One clause is marked where it is too narrow; several, at the
function's name; an `is`, at what it tests. A clause or arm that earlier
ones leave nothing to match is rejected too. A missing case is shown so:

```text
error: `parse_cmd` does not handle every list
  |
4 | parse_cmd([a, b]) -> a
  |           ^^^^^^ only lists of exactly two match
  |
  = note: the missing cases are `[]`, `[_]`, and lists of three or more, `[_, _, _, *_]`
  = help: add clauses for them, or a catch-all: `parse_cmd(_) -> …`
```

A numeral on `Nat` stands for its constructors, so `0` and an imported
`Succ(n)` cover a `Nat`; numerals alone never do. A missing number is shown
as a numeral, or by its constructor if that is imported. Otherwise only a
catch-all matches it. Clauses, or an `is`'s arms, that take a tag row apart
with no catch-all close it, so a caller cannot hand them a tag nothing
matches. An `if … is … then … else` closes nothing, since its `else` takes
everything the test does not match.

## Comparing in a pattern

A name in a pattern always binds, and a pattern binds each name once. To
compare, write `==name`. The name is one bound already, outside the
pattern or earlier in it, the nearest where both have it. The comparison
is the type's `equals`, after the rest of the pattern has matched and
before the guard.

```ruby ignore
found(r, node) -> r is Ok(==node)

strip_prefix([byte, *rest], [==byte, *prefix]) -> strip_prefix(rest, prefix)

merge([x, *xs], right is [y, *_]) if x <= y then [x, *merge(xs, right)]
```

`==name` compares a part, never a test's whole pattern, which is `x == y`.
`[a, a]` is rejected, with help to write `[a, ==a]`.

## Binding again

`=` binds a name on the lines below, to the end of the block it stands in,
whether or not it was bound before: a name bound again shadows the one
before it there, at any type, and the one before is seen again after the
block. A branch's, an arm's and a lambda's bindings are their own, so none
is seen after them, and no two ways meet holding a name. A test's or an
arm's pattern binds a name in scope again the same way, where it matched. A
binding that nothing reads gets a [warning](../lints.md): one that binds a
name again is what an assignment lost at the end of a branch would be.

```ruby
tally(xs, strict) -> (
  count = xs.len()
  (count, total) = if strict then (count + 1, xs.sum() * 2) else (count, xs.sum())
  (count, total)
)
```

```ruby
capped(limit, r) -> (
  r is Ok(limit) else return 0
  limit
)
```

## Rationale

### Why one way to write conditions?

So that a choice can move between a value, a clause and an arm without being
rewritten, and a reader learns it once. Until 2026-12-07 there were three: a
clause's guard was `if c -> a`, an arm's `if c then a`, and a value's `if c
then a else if d then b else e`.

A condition and a pattern ask different things, and the words say which. A
result follows `then` after a test, whether that is a condition or an arm's
pattern. `->` begins a function's body.

### Why may conditions share a head?

Clause heads are where most of the commas and brackets are
([syntax](syntax.md#what-do-commas-cost)), and a head written again says
nothing new. Of 460 guarded clauses in the standard library and the
examples, about 300 were followed by one with the same head. Written once,
it is plain that only the condition changes:

```ruby ignore
# Before
written(nanos) if nanos >= 1000000000 -> in_unit(nanos, 1000000000, 9, "s")
written(nanos) if nanos >= 1000000 -> in_unit(nanos, 1000000, 6, "ms")
written(nanos) if nanos >= 1000 -> in_unit(nanos, 1000, 3, "µs")
written(nanos) -> nanos.to_str().concat("ns")

# After
written(nanos)
  if nanos >= 1000000000 then in_unit(nanos, 1000000000, 9, "s")
  if nanos >= 1000000 then in_unit(nanos, 1000000, 6, "ms")
  if nanos >= 1000 then in_unit(nanos, 1000, 3, "µs")
  else nanos.to_str().concat("ns")
```

Haskell's guards are the model. Arms repeat a pattern far less, 4 times in
438 arms, and share one so that clauses and arms are alike.

The cost is a second way to write two clauses, which a layout rule settles,
and a case that moves on to the next without saying so where `else` is left
out. A missing case is still an error.

### Why no `else if`?

A value's `if` always has an `else`, so a second `if` before it can only be
the next condition, and the `else` between them says nothing. Without it the
conditions line up. They also read as the early returns above them do:

```ruby
size(n) -> (
  if n == 0 return "none"
  if n > 10 then "big"
  if n > 3 then "medium"
  else "small"
)
```

Keeping `else if`, for guards too, was tried first, as was a ladder of `if`s
for guards beside `else if` for values. The first was wordy, and the second
was two ways to write one thing. `elif` would be a keyword for what no word
says.

The cost falls on a choice squeezed into one line, `if a then x if b then y
else z`, which is harder to read than with `else if`; conditions have a line
each. A reader of Python may take the `if`s for separate tests. And `if …
then` can never come to mean "do this only where the condition holds", since
two in a row are one choice. It is an expression that gives a value, so Faun
has no use for that.

### Why does a nested `if` need parentheses?

Without them, an `if` that is another's result would take the conditions
below it:

```ruby ignore
f(a, b, c)
  if a then if b then "both"
  if c then "c"
  else "neither"
```

This looks like two guards and an `else`. It would be one guard, whose
result is a choice of three. The same holds after `return`, and a condition
that is an `if` is hard to read whatever it means.

### Why `if` and not `|` before a guard?

Haskell's `|` reads well, as "such that" does in mathematics. In Faun `|` is
already the `Bool` or, a pattern's alternatives and a lambda's bars. A guard
on the line below a body would be read as an or with it, and in an arm
`Ok(n) | ready` would be a guard or an alternative. OCaml and F# also use
`|` for the next pattern, not the next condition. `if` needs no explaining.

### Why `->` before a body, and not `=`?

`=` would make one symbol define values, types and functions, and leave
arrows to types. It was tried on the whole standard library and the examples
(2026-12-07) and turned down for how it reads:

- **A line's two halves blend together.** Both are often full of brackets
  and commas, and `->` is the one thing on the line that looks like nothing
  else: `merge(a, Node(_, k, v, l, r)) = joined(k, v, l, merge(a, r))`.
- **A function's head looks like a binding.** `energy([body, *rest]) = (` is
  followed by lines that are `name = value`.
- **Clauses are tried in order.** `place(_) -> Err(BadColor)` reads as
  "reduces to". As an equation it is false for every value that an earlier
  clause matches.

In Haskell the same `=` is easier to see, since a call has no brackets or
commas and each guard has its own line.

The cost is that `->` means two things. After a `:` it is a pure function's
type, where an effect's is `=>`, and after a head it begins the body, for an
effect too: `main! : Host => []`, then `main!(host) -> …`.

### Why `is` and no `match` or `when`?

One operator asks one question, whether a value has a shape, at every
arity. `r is Ok(v)` is the test; `r is ( … )` with arms is the many-way
match. A test grows into arms without changing keyword, and the language
spends no keyword on a second spelling of "matches". The form still says
whether coverage is checked: the parentheses and `then` arms are, a bare
test in a condition is not.

The draft before it proposed `when value ( clauses )`, after Kotlin, its
arms written as a definition's clauses. It cost a keyword, and `match`,
the familiar one, is a name parsers and templates want; `when x(` read as a
call of `x`, so the space before `(` would have mattered; and an unclosed
`when` ran on through every clause after it, which have the same tokens as
arms. `is` with arms did the same work with none of those, and so
superseded it before it was built. The draft and the other spellings
weighed are in [the domain](pattern-matching-domain.md#the-when-draft).

Ori kept `when` beside `if … is` so that the keyword told a reader the
checker would break this code when the type grew. Faun keeps that signal in
the shape of the form instead. The cost is the parentheses around
alternatives, `x is (A | B)`, since `|` is also the `Bool` or; freeing `|`
by making the `Bool` operators words, `and` and `or`, would change every
`Bool` expression to save them.

### Why do tests bind names along `&`?

So a body can test a value it computed and go on with what it found,
without a helper. Before tests, the heap and graph libraries carried
helpers such as `visiting`, `drained`, `stepped`, `climb_past`, `sink_past`
and `enter` that existed only to destructure one computed value, each with a
made-up name, a signature longer than its body, and its caller's context
passed in by hand: `stepped` took `settled`, `node` and `route` only because
it could not see them, and `sink_past` took six parameters. The heap's
sift-down, one loop with one comparison in a textbook, was read across
`sink`, `cheaper`, `either` and `sink_past`. Ori's own code showed the same
pressure: an arm whose body at once matched another computed value
appeared 72 times, mostly two-way steps in parsers.

Dijkstra's walk back along a path shows the difference:

```ruby ignore
# With a helper
back(settled, node, route) -> (
  step = settled.get(node).ok_or(Err(Unreachable))
  stepped(settled, node, step, [node, *route])
)

stepped : (Settled(e), Nat, Result(Step(e), [Unreachable]), List(Nat)) -> Result(List(Nat), [Unreachable])
stepped(_, _, Err(Unreachable), _) -> Err(Unreachable)
stepped(settled, node, Ok({from, *}), route)
  if from == node then Ok(route)
  else back(settled, from, route)

# With a test
back(settled, node, route) -> (
  settled.get(node).ok_or(Err(Unreachable)) is Ok({from, *}) else return Err(Unreachable)
  walked = [node, *route]
  if from == node then Ok(walked) else back(settled, from, walked)
)
```

Not every helper was of this kind: a guard on a definition's own
parameters, or a step any language would name, stays clauses.

A name is seen only where its test is known to have held, which `&`
evaluating its right side only where the left held makes sound. The cost
is flow-sensitive scope: where a name is seen depends on `&` and `else`
lines, not only on blocks. A use where it is hidden is rejected with the
reason.

### Why leaving lines instead of nesting?

An early exit closes a case: once `popped is Ok(…) else return state` has
run, nothing below thinks about an empty heap, where a nested branch holds
the case open to the end of its `else`. Dijkstra's `back` became three flat
lines.

The cost is that the leave is at the line's end: a line begins like any
expression and says it leaves only at `else return`. `return` is written at
every exit, so a search for it finds each one but `?`.

### Why two leaving lines?

They do two jobs. An `else` line takes a value apart or checks what should
hold, its names continuing below: `r is Ok(v) else return 0`. An `if` line
bails out on a case, nothing continuing from it: `if n is Bot return Bot`.
With one direction only, every leave an `else` line, a line bailing out
had to be negated to fit, `!(n is Bot) else return Bot`, `n == 0 else
return 0`. The cost is a second form a reader learns, each reading its
own way round.

Neither line begins with a keyword of its own. Both fresh designs drawn up
for [the domain](pattern-matching-domain.md#decided) chose `guard`, and the
line was first built as `expect condition else …`; but `return` already
marks the leave and `else` the direction, and `expect` in a body would have
meant both an assumption and a leave, told apart at the line's end. `if c
else return x` was turned down for the same reason: a keyword where the
`else` already says it.

### Why no `return` expression?

So every exit is easy to see. `return` is the result of a condition or an
arm that is a line's whole value, and nothing else. A `return` anywhere in an
expression,
or `??` with an exit as Zig's `orelse` is, `v = x ?? return 0`, would let a
leave hide inside an operand; `??` would also serve only a `Result`, a
second way to write what an `else` line writes. Syntax is spent on what a
method cannot do, leaving a clause or bringing names into scope; choosing a
value is a method's job, so a default for a failed `Result` is `ok_or`,
not an operator.

### Why not `let … else`, as Rust has?

`Ok(v) = x else return 0` puts the pattern first where every other test
puts the value first. In Faun the order says whether a line can fail: `P =
expr` cannot, `expr is P` can, and a binding whose pattern can fail is
rejected with advice to write the test.

### Why is a clause that cannot run an error?

A clause or arm after others that match all it does is never chosen:
`f(0) -> 2` after `f(_) -> 1`, or a catch-all after every case. Rust, OCaml
and Haskell warn of it. Faun has no warnings, and the program says two
things of one value, of which only the first is true, so it is rejected.

The cost is that a catch-all cannot stand ready for a constructor added
later. The missing case is then an error, which says where to handle it.
A range is judged as if it matched anything, so one that earlier ranges
tile is accepted.

### Why don't guards count toward coverage?

A guard is any `Bool`, and no checker can say which values an arbitrary
predicate admits. Leaving guards out keeps coverage decidable, quick
(Maranget's usefulness algorithm), and able to name a missing value. The
same holds for every pattern that is really a test: a range is two
comparisons, a string or a word's numeral is `equals`.

The cost is an `else` even where the conditions plainly tile the values, as
`n < 10` and `n >= 10` do. The recourse is to say the shape in
the pattern rather than the guard: what a pattern says, the checker checks.

### Why is a missing case still an error, now that termination is not checked?

Ori rejected a missing case because a match that can get stuck is a partial
function, and Ori had none. Faun gave up proving that calls come back; it
did not give up saying what every match does.

- **There is nowhere for a missed value to go.** Faun has no exceptions,
  and a Barb match has an arm for every constructor with no
  default. Accepting a missing case would mean inventing a trap that every
  target returns with some exit status: hidden control flow, which Faun
  has none of.
- **The check is cheap and certain.** Proving termination was slow and
  fragile, and rejected good programs; coverage is decidable, local to one
  group of clauses, and its diagnostic names the value missed.
- **It is the alarm when a type grows.** A constructor added later breaks
  every match that does not handle it. A `_` opts out, and says so.
- **Rows depend on it.** Clauses or arms with no catch-all close a tag row, so
  callers may not pass them a tag nothing matches.

The cost is writing a case that cannot happen. The recourse is a type that
cannot hold it.

### Why `==name`?

A pattern should read one way whatever is in scope, so a name in it always
binds. Comparing needs its own mark, and `==` already means equal. The
alternatives were a guard, which is what Ori asked for, and Elixir's pin,
`^name`, a new sigil. `==` touches the name it compares, so `a ==b` is
rejected and a missing comma is never read as a comparison.

A name in scope written in a pattern was at first rejected, to guard against
meaning a comparison. That made a pattern's names read by what was in
scope, and cost steps: a worklist destructured as `ready is [node, *rest]`
needed `ready = rest` after it. With `==name` to say compare, the error
continued 2026-10-11.

### Why `is` for the whole and its parts?

`right is [y, *_]` names the whole value and destructures it, after Finch's
penultimate conditional syntax: `is` means "which is" there as it does in a
test. Rust's and Haskell's `@` is a token for it, and OCaml's and Roc's
`as` a keyword; Faun needed neither.

### Why can't a name written twice ask for equality?

It did at first: `strip_prefix([byte, *rest], [byte, *prefix])` reads as its
definition. But a name then meant three things. Twice in a clause's
parameters it compared, twice in a lambda's it was rejected, and in a test
the name of a parameter bound again. Among many parameters a comparison
was easy to miss, as in `add_aligned(fmt, s, xa, s, xb, e)`.

Now a name binds and `==name` compares, wherever they are. The cost is two
characters, `[==byte, *prefix]`, in the thirteen patterns that used it.

### Why are patterns spelled as the expressions that build them?

One spelling to learn, and a pattern is a picture of the value it matches:
`[x, *rest]` builds a list and takes one apart, `Ok(v)` builds and tests a
result, `(a, b)` swaps. A value written by `to_str`, `Invalid(3)` or `[1,
2, 3]`, is also the pattern that matches it.

The exceptions are the tests, which build nothing: ranges, `==name`,
`name is pattern`, and a list's end, `[*init, last]`,
which takes a list apart from the end but is rejected where a list is
built, offering `init.append(last)`.

### Why does `=` bind again, as a shadow?

A step is a name bound again: `degrees = degrees.put(target, degree)`, or
`(seen, group) = walk(graph, [start], seen, [])`. Faun first rejected binding
a name twice, which cost a fresh name for every step, `degrees2`. Binding
from here on, Python's way, carried a branch's assignment past the branch
and a loop's into its next round, which cost resolution a merge of every
name each way bound again; with loops gone
([iteration](../iteration.md)), only `if c then (x = a)
else {}` needed it, which `x = if c then a else x` says in one line.
Shadowing alone would let a branch's `count = count + 1` vanish after the
branch without a word, which is why a binding that nothing reads gets a
warning.

The cost is that a reader meeting a name must look above for every line
binding it, and a typo, `totl = total + 1`, binds a new name, which the same
[warning](../lints.md) catches.
Values have no identity, so `snapshot = order` stays what it was when
`order` is bound again.

### Why one `=`, and no `:=` or sigil for a step?

A separate operator for binding again, `x := x + 1`, would show every step
on its line and reject a typo rather than leave it to a lint; but it is a
second binding operator for what one `=` says. The loops draft marked a
name a loop changed with `$` at every use, `$order.append(node)`, a sigil
on every mention. A name holding one type everywhere, as first built,
needed a fresh name for each step of a straight line converting a value,
`Str` to `Nat`; a shadow takes any type.

### Why is `order.append(node)` alone on a line refused?

Nothing changes in place: a method returns a new value and changes nothing
it was given, so a step is `order = order.append(node)`. Writing the
answer back to `order` would make whether a line changes a name hang on
the line's shape and the method's type. A list nothing else holds is still
written where it lies, so the step costs what a mutation would
([memory](../machine/memory.md)).

### Why parentheses for a block?

A clause is `pattern -> expression`, and a block makes a body of several
lines one expression. Before blocks, a body was the lines after its
clause's `->`, and a pass after parsing decided which lines were whose. A
body may hold an effect call on a line of its own anywhere, so after a
body ending in one, `Edge(e) = {target: Nat, weight: e}` could be a binding
in the body or an alias, and only indentation, which the grammar ignores,
told which. With blocks the top level holds no bindings, every item is
whole when the parser reads it, the grammar stays LL(1), and lambdas get
bodies, which ended helpers such as the graph library's `relax`,
`discover` and `gather` written partly to hold an intermediate value. A
block is a node an editor can select and fold.

Braces, as Ori's blocks are, would clash with records: `{x}` puns a field.
Parentheses already group, and after the first expression the next token
says whether they hold a grouping, a tuple or a block. Layout, a line at
column 0 as an item, is ruled out by the [syntax](syntax.md) goals.

The cost is a `)`, in practice a line, on every body of several lines:
536 of about 3,165 clauses changed when blocks came in. A missing `)` can
run far, so an unclosed block is told at its `(` where a line in it runs
into a clause's `->` or a signature's `:`, neither of which a block holds.
One meaning changed: inside parentheses, `(a` then `-b` on the next line is
two lines, as at the top level, where it had been `a - b`.

### Why does a block ending in no value answer `{}`?

So a block whose last line is a binding or a leaving line needs no `{}`
line written after it, as Rust's block ending in a statement returns `()`.
Arms that only do effects, and a block ending where a leaving line continues,
end plainly. The cost is that a body ending in a binding by mistake is a
type mismatch where its answer is used, not an error at the line, and
where nothing is declared it may go unnoticed until a caller uses it; the
mismatch notes that such a block returns `{}`, and points at its last line.

## History

- **2026-09-29:** blocks were proposed, approved and built the same day,
  after the graph library's `Edge(e) = {target: Nat, weight: e}` would not
  parse. Every body of several lines and every `where` list of several
  lines was migrated by script, and the pass grouping lines into items
  went.
- **2026-10-01:** a draft proposed `when value ( clauses )` for branching
  on a computed value. Discussing its further steps led to the conditions
  proposal on 2026-10-03, and to the exploration in
  [the domain](pattern-matching-domain.md) on 2026-10-04.
- **2026-10-04 to 10-07:** conditions were built a part at a time: `if c
  then a else b` and short-circuiting `&` and `|` (10-04); `is` as a test,
  and an error of binding a name already in scope (10-05); `name is
  pattern`, `==name`, and guards whose test binds for the clause's body
  (10-06); then arms, join points so `?` and leaves work from any branch,
  `if` leaving lines, and `=` binding a name from here on, past branches and
  across a loop's rounds (10-07). The leaving line was first built as
  `expect condition else …`; the keyword continued 10-07.
- **2026-10-11:** a pattern binds a name in scope again where it matched,
  as `=` did, ending the error of 10-05.
- **2026-10-12:** an effect's answer may be tested where an `if` or `is`
  stands; a name bound again on ways that meet is held to one type only
  where it is read after they meet.
- **2026-10-14:** conditions were approved, superseding the `when` draft,
  and a test or arms of a value holding a resource were built.
- **2026-10-16:** an arm's value follows `then`, not `->`, and an arm may
  leave in its place. Parsing a value of several fields from keyed input
  asked for it: an arm for each key, and one leaving with the error.
- **2026-10-18:** a block ending in a binding or a leaving line returns
  `{}`, where it had been rejected as having no answer.
- **2026-11-10:** with loops removed, binding from here on became
  shadowing, and a binding again that nothing reads is rejected; `continue`
  and `break`, which leaving lines and arms had taken beside `return`, went
  with loops ([iteration](../iteration.md)).
- **2026-12-06:** a name written twice in a pattern came to be rejected, and
  `==name` came to reach a name bound earlier in its own pattern.
- **2026-12-06:** a clause or arm that cannot run came to be rejected. It
  had been left to a linter.
- **2026-12-06:** a binding again that nothing reads came to be a warning,
  where it had been rejected, and so did a first binding nothing reads.
- **2026-12-07:** conditions came to be written one way. A guard's result
  follows `then`, not `->`; several conditions share a clause's head or an
  arm's pattern; `else if` became `if`; an `if` may return early where it is a
  line's whole value; and an `if` needs parentheses as a condition or a
  result. A script migrated every program, and each compiled to the same
  code as before.

## Related

- [Pattern matching, the domain](pattern-matching-domain.md): the exploration,
  other languages' spellings, the designs weighed and the `when` draft
- [Iteration](../iteration.md): walks, and why there are no loops
- [Effects](effects.md): effects in tests, and how a test destructures a
  value holding a file
- [Tags](../values/tags.md): rows, and how coverage closes them
- [Types](../types.md): aliases with parameters, which blocks made possible
- [Lints](../lints.md): the choices between forms left to a linter
