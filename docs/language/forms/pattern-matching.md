# Pattern matching

This note owns destructuring: patterns and where they stand, the conditions
that choose a result, the `is` test and its arms, the lines that return
early, what a group of clauses or arms must cover, how a name in a pattern
binds, and blocks. Why there are no loops is in [iteration](../iteration.md).

## Patterns

The [grammar](../../../crates/syntax/src/grammar.ebnf) states the forms.

- **A pattern that cannot fail binds with `=`; one that can fail is
  tested.** `(x, y) = point` defines, with its names on the left.
  `lookup(key) is Some(v) else return …` asks, with its names on the right,
  in scope wherever the test is known to hold. A function's clauses and a
  test's arms are tests too, a list of cases: each case writes its pattern
  first, and a value it does not match falls through to the next. A binding
  with an `else` is rejected, and a test that cannot fail is warned of,
  each with the other form as its help.
- **Where a pattern stands:** a clause's parameters, a test `value is
  pattern`, an arm of `value is ( … )`, a binding, and a lambda's
  parameters. A binding and a lambda's parameters cannot fail, so their
  pattern must match every value it is passed: a name, a tuple, a type of
  one constructor, such as `|Box(n)|` or `|Point({x, y})|`, and any
  nesting of those. A pattern that can fail, `|Ok(v)|` or one constructor of
  several whose others can be built ([coverage](#coverage)), is rejected; name the argument and test it on a line of the
  body, `value is Ok(v) else return …`.
- **A lambda's parameter may name the whole and destructure it,**
  `|f is Finder(s)|`, as a clause's parameter may. A binding cannot, as in
  `whole is P = value`, since a line of its own names the whole.
- **A pattern is spelled as the expression that builds its value.** Three
  forms build nothing: a range `0..9`, `==name`, and `name is pattern`. A
  list's end `[*init, last]` matches the last elements, and builds a list by
  appending them: `[*init, last]` is `init.append(last)`.
- **A list pattern has one `*`.** A built list may copy several, `[*xs,
  0, *ys]`, but a pattern with two could split a list more than one way.
- **A name always binds,** and a pattern binds each name once. Alternatives,
  `A(n) | B(n)`, bind the same names at the same types.
- **`==name` compares a part** with a name already bound, outside the
  pattern or earlier in it. It calls the type's `equals`, after the rest of
  the pattern has matched and before the guard.
- **`name is pattern`** binds the whole value and destructures it.

## Conditions

A choice between results is written one way: any number of `if condition
then result`, then `else` and the last result. Conditions are tried in
order, and the first that is true decides. The same lines are a value, a
clause's guards or an arm's guards.

- **A value needs its `else`.** A clause or an arm may omit it, and where no
  condition is true the next clause or arm is tried.
- **Adjacent clauses with the same head may write the head once,** with a
  condition on each line below it.
- **A result follows `then`,** and is never a `return`. An early return is
  a [line of its own](#leaving-lines) or an arm's whole result.
- **An `if` needs parentheses** as a condition, or straight after `then` or
  `return`. There is no `else if`: the next condition is a plain `if`.
- **An arm's first condition is on its pattern's line.** Elsewhere line
  breaks and indentation mean nothing.
- **What a condition binds** is in scope in its own result only.

Layout is a formatter's job. Until there is one, a single condition stays on
its line where it fits, and two or more have a line each. Where one result is
short and the other is a long block, keep the block flat: put the short case
first, as a clause of its own or an early return.

## Tests and arms

- **A test,** `value is pattern`, is a `Bool`. The names it binds are in
  scope only where the test is known to have passed: along the rest of an
  `&` chain, in the `then` of an `if`, in a clause's body after its guard,
  and on the lines below an `else` line. After `|`, only a name that both
  sides bind is in scope. A name under `!` is not.
- **Alternatives after `is` are parenthesized,** `x is (A | B)`, since `|`
  is also the `Bool` or.
- **A test is neither chained nor compared.** `a is P is Q` and `x is 3 ==
  y` are rejected.
- **A step marked `!` or `?` is rejected where it might be skipped:** on
  the right of `&` or `|`, and in a clause's or an arm's guard. The rule
  is one for both marks, and is in [effects](effects.md#effects).
- **Arms,** `value is ( … )`, choose the first arm whose pattern matches
  and, where it has conditions, has one that is true. An arm's value follows
  `then`, and every arm has the same type.
- **An arm may return early,** `P return value`, which adds nothing to the
  arms' type. That is allowed only where the `is` is a line's value, a
  binding's value or a body's result. An arm with conditions returns early
  from a block: `P then (`, a line `if c return value`, and its value.

Which of clauses, arms and `if … then … else` to write where is for a
[lint](../../compiler/lints.md), not the compiler.

## Blocks

A block is lines in parentheses: bindings and effect calls, then the result.
It may stand wherever an expression may.

- **Scope:** a block's bindings are in scope in its later lines and nowhere
  else.
- **Value:** its last line, or `{}` where that line is a binding or a
  leaving line.
- **A line that is neither a binding nor the last** must be an
  [effect](effects.md) call. A value that is computed and discarded is
  rejected.
- **`?` and `return`** return from the clause or lambda that contains the
  block, not from the block.

## Leaving lines

- **`condition else return value`** continues where the condition is true,
  with its names in scope below, and returns from the clause where it is
  false. To do something before leaving, return a block: its effect
  lines run, and its last value is returned:

  ```text
  x is Ok(v) else return (
    host.println!("bad")
    host.exit!(2)
  )
  ```

- **`if condition return value`** returns where the condition is true. The
  names the condition binds are in scope in the returned value only.

Besides these lines, `return` is only the whole result of an arm, where its
`is` is a line's whole value. So every exit from a body is a `return` or a
`?` that no larger expression hides.

## Coverage

A definition's clauses, and the arms of an `is`, must cover every value they
destructure. A missing case is an error that shows examples of it. So is a
clause or arm that can never be chosen because earlier ones match every
value it does.

- **A guard covers nothing,** since it may fail. Neither does a pattern that
  tests equality or order: a range, a string, a numeral of any type but
  `Nat` or `Int`, and `==name`.
- **A numeral on `Nat` is one of its constructors,** so `0` and an imported
  `Succ(n)` cover a `Nat`, and numerals alone never do.
- **A tag row with no tags, `[]`, has no values,** so a case of it is never
  missing. `Ok(v) = r` is a binding where `r` is a `Result(a, [])`, since
  its `Err` cannot be built. Whether a lookup can miss is never proved from
  values
  ([why not](#why-not-accept-a-lookup-the-compiler-proves-cannot-miss)).
- **Clauses or arms that destructure a tag row with no catch-all close the
  row,** so a caller cannot pass a tag that nothing matches
  ([tags](../values/tags.md)). An `if … is … then … else` closes nothing,
  since its `else` takes everything the test does not match.

## Binding again

`=` binds a name for the lines below, to the end of its block, whether or
not the name was bound before. A name bound again shadows the earlier
binding there, at any type, and the earlier binding is in scope again after
the block. The bindings of a branch, an arm and a lambda are their own, so
none is in scope after it. The pattern of a test or an arm binds a name
already in scope the same way, where it matched. A binding that nothing
reads gets a [warning](../../compiler/lints.md).

## Open questions

- **Relational patterns,** C#'s `Ok(< 0)`. Ranges such as `_..-1` cover the
  integers, so these would be for floats.
- **A bare `expect` in a body,** an assumption checked in development that
  binds nothing. Until it is designed, `expect` in a body is rejected.
- **A recursive local function,** a lambda bound to a name that calls
  itself, would end the passing of context to a recursive helper by hand.
  Clauses would remain the top-level form. A lambda bound to a name that
  does not call itself is built
  ([functions](../values/functions.md#definitions-values-and-lambdas)).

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
([syntax](syntax.md#what-do-commas-cost)), and a repeated head says nothing
new. Of 460 guarded clauses in the standard library and the examples, about
300 were followed by one with the same head. Written once, it is plain that
only the condition changes.

Haskell's guards are the model. Arms repeat a pattern far less, 4 times in
438 arms, and share one so that clauses and arms are alike.

The cost is a second way to write two clauses, which a layout rule settles.
Also, where `else` is omitted, a case moves on to the next clause without
saying so. A missing case is still an error.

### Why no `else if`?

A value's `if` always has an `else`, so a second `if` before it can only be
the next condition, and an `else` between them says nothing. Without it the
conditions line up, and they read as the early returns above them do.

Keeping `else if`, for guards too, was tried first and was wordy. A ladder
of `if`s for guards beside `else if` for values was two ways to write one
thing. `elif` would be a keyword for what needs no word.

The cost falls on a choice written on one line, `if a then x if b then y
else z`, which is harder to read than with `else if`. A reader of Python may
take the `if`s for separate tests. And `if … then` can never come to mean
"do this only where the condition is true", since two in a row are one
choice. An `if` is an expression with a value, so Faun has no use for that.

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
result is a choice of three. The same is true after `return`, and a
condition that is an `if` is hard to read whatever it means.

### Why `if` and not `|` before a guard?

Haskell's `|` reads well, as "such that" does in mathematics. In Faun `|` is
already the `Bool` or, a pattern's alternatives and a lambda's bars. A guard
on the line below a body would read as an or with it, and in an arm `Ok(n) |
ready` would be a guard or an alternative. `&` reads as a test's `is P & c`
does, but a guard containing `|` would need parentheses. `if` needs no
explaining.

### Why `->` before a body, and not `=`?

`=` would make one symbol define values, types and functions, and leave
arrows to types. It was tried on the whole standard library and the examples
(2026-12-07) and rejected for how it reads:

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

### Why `is`, with the value first?

`x is P` reads as a question and is a `Bool`, so it composes with `&`, and
its names continue to whatever is known to follow its success. This is
Cheng and Parreaux's
[ultimate conditional syntax](https://lptk.github.io/files/ucs-paper.pdf)
and Finch's
[penultimate conditional syntax](https://dotat.at/@/2025-05-13-if-is.html):
pattern matching as a generalization of `if`. Two designs drawn up
independently from a brief with no syntax in it also arrived at `is` with
names that continue.

Rust's `if let P = x` keeps a binding's order, pattern first, but `=` inside
a condition reads as a test of equality. A method, `x.matches(Ok(_))`,
binds nothing.

Not taken from the two papers:

- **Splits,** which continue a condition from a shared prefix, `if x == 0
  then … > 0 then …`. They depend on an offside rule, and arms do their
  work.
- **`let` inside a condition,** against rightward drift. Leaving lines
  prevent the drift.
- **View patterns,** Haskell's `(len -> 0)`. A guard does it.

### Why does a binding put its names first, and a test last?

Each form reads in the order it is used. A binding defines names, so they
come first, where a reader looks for a definition, as in `total = 0`. A
test asks a question of a value, so the value comes first, and the names it
binds continue to the lines after, which run only where it succeeds. A
case among several starts with what it matches, so the cases line up.

One form for both was tried on paper. Value first everywhere, `point is
(x, y)`, makes a definition read as a question, and multi-line tuples and
repeated updates, `total = total + x`, harder to scan. Pattern first
everywhere, Rust's `let P = v else …`, puts `=` inside a condition, where
it reads as equality. Reading patterns by position, so that only a
binding's pattern is read as an expression first, was built and measured:
the grammar grew from 59 productions to 67, the parser by about a hundred
lines, and a binding's missing cases came to be reported by the parser
without the coverage check's list of them.

### Why `is` and no `match` or `when`?

One operator asks one question, whether a value has a shape, at every
arity. `r is Ok(v)` is the test, and `r is ( … )` with arms is the many-way
match, after Finch. A test grows into arms without changing keyword, and
the language spends no keyword on a second spelling of "matches". The form
still says whether coverage is checked: arms are, a bare test in a
condition is not.

The alternatives each cost more:

- **`when value ( clauses )`,** after Kotlin, was drafted first. It cost a
  keyword. `when x (` read as a call of `x`. An unclosed `when` ran on through every clause after it,
  since a clause has the same tokens as an arm.
- **`match`** is familiar, and is a name that parsers, regular expressions
  and templates want.
- **A postfix block,** `x.( P -> e … )`, needs no keyword and is cryptic.
- **Lambdas of several clauses,** `x.match(|P| e, |Q| f)`, need no new
  construct and are heavy, a lambda for each arm.
- **Only helpers,** a definition for each branch on a computed value. See
  [the next question](#why-do-tests-bind-names-along-).

Arms are written a line apiece, as a block's lines are, with no separator.
So a pattern after the first that begins with `-` reads as a subtraction
from the arm before it, and is written in parentheses: `(-1) then …`.

The costs are two. Arms on a parameter, `f(x) -> x is (…)`, do what clauses
do, which is left to style. And alternatives need parentheses, `x is (A |
B)`, since `|` is also the `Bool` or. Freeing `|` by making the `Bool`
operators words, `and` and `or`, would change every `Bool` expression to
save them.

### Why do tests bind names along `&`?

So a body can test a value it computed and continue with what it found,
without a helper. Before tests, the heap and graph libraries had eight
helpers that existed only to destructure one computed value. Each had an
invented name, a signature longer than its body, and its caller's context
passed in by hand. The heap's sift-down, one loop with one comparison in a
textbook, was spread across four definitions. Ori's code showed the same
pressure: an arm whose body immediately matched another computed value
appeared 72 times.

A guard on a definition's own parameters, or a step any language would
name, is still clauses.

A name is in scope only where its test is known to have passed. That is
sound because `&` evaluates its right side only where the left was true. The
cost is flow-sensitive scope: where a name is in scope depends on `&` and
`else` lines, not only on blocks. The error for a use where it is hidden
gives the reason.

### Why leaving lines instead of nesting?

An early return closes a case. Once `popped is Ok(…) else return state` has
run, nothing below considers an empty heap, where a nested branch keeps the
case open to the end of its `else`.

The cost is that the `return` is at the line's end: a line begins like any
expression and says that it may return only at `else return`. `return` is
written at every exit, so a search for it finds each one but `?`.

### Why two leaving lines?

They do two jobs. An `else` line destructures a value or checks what should
be true, and its names continue below: `r is Ok(v) else return 0`. An `if`
line returns on a case, and nothing continues from it: `if n is Bot return
Bot`. With `else` lines only, a line that returns on a case had to be
negated to fit, `!(n is Bot) else return Bot`. The cost is a second form
for a reader to learn.

Neither line begins with a keyword of its own. `guard condition else …`
and `if condition else return x` would put every exit at the left margin,
for a keyword that says what `return` and `else` already say. The line was
first built as `expect condition else …`, and in a body `expect` would have
meant both an assumption and an early return.

### Why no `return` expression?

So every exit is easy to see. `return` ends a leaving line or is the whole
result of an arm, and nothing else. A `return` anywhere in
an expression, or `??` with an exit as Zig's `orelse` is, `v = x ?? return
0`, would let an exit hide inside an operand. `??` would also serve only a
`Result`, as a second way to write what an `else` line writes.

Syntax is spent on what a method cannot do: returning from a clause, or
bringing names into scope. Choosing a value is a method's job, so a default
for a failed `Result` is `ok_or`, not an operator.

### Why is `return` not a condition's result?

So an early return is spelled one way, at the start of a line, and a value
never hides one. For a day a `return` could stand wherever a `then` could:
`discount = if stock == 0 return Err(SoldOut) else 0`, and after an arm's
guard. Nothing but the examples written to show the form used it, since the
line `if stock == 0 return Err(SoldOut)` above the binding says the same
and reads better. The rule is now the same for a value, a clause and an
arm: none has a `return` among its results.

The cost is that an arm may return, `P return x`, and an arm with a
condition may not. Its recourse is a block in the arm, or the test on a
line before the `is`.

### Why not `let … else`, as Rust has?

`Ok(v) = x else return 0` puts the pattern first where every test puts the
value first, and a second line is needed for a condition on what it bound.
In Faun the order says whether a line can fail: `P = expr` cannot, `expr is
P` can. A binding whose pattern can fail is rejected, and the error says to
write the test.

### Why not accept a lookup the compiler proves cannot miss?

`Ok(item) = list.get(2)` could be accepted where the index is known to be in
range, sparing the placeholder that `ok_or` takes for a miss that cannot
happen. Rules that need no solver, such as a literal index, an index from
walking the same list, or a length check before the read, reach none of the
placeholders in the ported benchmarks. Those are mostly handles into tables
kept in records, which need indexed or refinement types
([dependent types](../dependent-types.md)). Accepting what Barb's bounds
show instead would let an optimizer change stop a program compiling. And
where Barb shows an index in range, the placeholder is never built. So only
the rule that needs no proof is kept: a binding compiles where its type's
other cases cannot be built.

### Why is a clause that cannot run an error?

A clause or arm after others that match every value it does is never
chosen: `f(0) -> 2` after `f(_) -> 1`, or a catch-all after every case.
Rust, OCaml and Haskell warn. In Faun the program says two things about one
value, of which only the first is true, so it is rejected.

The cost is that a catch-all cannot be written in advance for a constructor
added later. The missing case is then an error, which says where to handle
it. A range is treated as matching anything, so a range that earlier ranges
tile is accepted.

### Why don't guards count toward coverage?

A guard is any `Bool`, and no checker can say which values an arbitrary
predicate admits. Leaving guards out keeps coverage decidable, quick
(Maranget's usefulness algorithm), and able to name a missing value. The
same is true of every pattern that is really a test: a range is two
comparisons, and a string or a word's numeral is `equals`.

The cost is an `else` even where the conditions plainly tile the values, as
`n < 10` and `n >= 10` do. The recourse is to say the shape in the pattern
and not the guard: what a pattern says, the checker checks.

### Why is a missing case still an error, now that termination is not checked?

Ori rejected a missing case because a match that can get stuck is a partial
function, and Ori had none. Faun stopped proving that calls return. It did
not stop saying what every match does.

- **There is nowhere for a missed value to go.** Faun has no exceptions,
  and a Barb match has an arm for every constructor with no default.
  Accepting a missing case would mean inventing a trap: hidden control
  flow, which Faun has none of.
- **The check is cheap and certain.** Proving termination was slow and
  fragile, and rejected good programs. Coverage is decidable, local to one
  group of clauses, and its error names the value missed.
- **It is the alarm when a type grows.** A constructor added later breaks
  every match that does not handle it. A `_` opts out, and says so.
- **Rows depend on it.** Clauses or arms with no catch-all close a tag row,
  so callers may not pass them a tag nothing matches.

The cost is writing a case that cannot happen. The recourse is a type that
cannot contain it.

### Why `==name`?

A pattern should read one way whatever is in scope, so a name in it always
binds. Comparing needs its own mark, and `==` already means equal. The
alternatives were a guard, which is long and easy to forget, and Elixir's
pin, `^name`, a new sigil. A `==` after a value compares, so `[a ==b]`,
missing a comma, is a comparison, which a pattern rejects.

A pattern that named something already in scope was at first rejected, to
guard against meaning a comparison. That made a pattern's meaning depend on
what was in scope, and cost steps: a worklist destructured as `ready is
[node, *rest]` needed `ready = rest` after it.

### Why `is` for the whole and its parts?

`right is [y, *_]` names the whole value and destructures it, after Finch:
`is` means "which is" there as it does in a test. Rust's and Haskell's `@`
is a new token, and OCaml's and Roc's `as` a keyword. `=` inside a pattern
would end a binding's left side early.

### Why can't a name written twice ask for equality?

It did at first: `strip_prefix([byte, *rest], [byte, *prefix])` reads as its
definition. But a name then meant three things. Twice in a clause's
parameters it compared, twice in a lambda's it was rejected, and in a test
the name of a parameter bound again. Among many parameters a comparison
was easy to miss, as in `add_aligned(fmt, s, xa, s, xb, e)`.

A name binds and `==name` compares, wherever they are. The cost is two
characters, `[==byte, *prefix]`, in the thirteen patterns that used it.

### Why are patterns spelled as the expressions that build them?

One spelling to learn, and a pattern is a picture of the value it matches:
`[x, *rest]` builds a list and destructures one, `Ok(v)` builds and tests a
result. A value written by `inspect`, `Invalid(3)` or `[1, 2, 3]`, is also
the pattern that matches it.

The exceptions are the tests, which build nothing: ranges, `==name` and
`name is pattern`. A list's end, `[*init, last]`, builds the list it
matches, as `init.append(last)` does, at the same cost: a list nothing else
reads is appended in place. A built list may also copy several lists,
`[*xs, *ys]` as `xs.concat(ys)`, which a pattern cannot match: where one
list ends and the other begins would be ambiguous.

### Why does `=` bind again, as a shadow?

A step is a name bound again: `degrees = degrees.set(target, degree)`. The
designs tried, in order:

- **No rebinding** cost a fresh name for every step, `degrees2`.
- **Binding from here on,** Python's model, carried a branch's assignment
  past the branch and a loop's into its next round. Resolution had to merge
  every name that any branch bound again. With loops gone
  ([iteration](../iteration.md)), only `if c then (x = a) else {}` needed
  it, which `x = if c then a else x` says in one line.
- **Shadowing** alone lets a branch's `count = count + 1` vanish after the
  branch silently. A binding that nothing reads gets a warning, which
  catches that case.

The cost is that a reader who meets a name must look above for every line
that binds it. A typo, `totl = total + 1`, binds a new name, which the same
[warning](../../compiler/lints.md) catches. Values have no identity, so `snapshot =
order` stays what it was when `order` is bound again.

### Why one `=`, and no `:=` or sigil for a step?

A separate operator for binding again, `x := x + 1`, would show every step
on its line and make a typo an error. It is a second binding operator for
what one `=` says. The loops draft marked a name that a loop changed with
`$` at every use, `$order.append(node)`, a sigil on every mention. A name
kept to one type everywhere needed a fresh name for each step that converts
a value, `Str` to `Nat`. A shadow takes any type.

### Why is `order.append(node)` alone on a line rejected?

Nothing changes in place: a method returns a new value and changes nothing
it was passed, so a step is `order = order.append(node)`. If the line wrote
the result back to `order`, whether a line changes a name would depend on
the line's shape and the method's type. A list that nothing else references
is still updated in place, so the step costs what a mutation would
([memory](../../compiler/memory.md)).

### Why parentheses for a block?

A clause is `pattern -> expression`, and a block makes a body of several
lines one expression. Before blocks, a body was the lines after its clause's
`->`, and a pass after parsing decided which lines belonged to which clause.
After a body ending in an effect call, `Edge(e) = {target: Nat, weight: e}`
could be a binding in the body or an alias, and only indentation, which the
grammar ignores, said which.

With blocks every item is complete when the parser reads it, the grammar
stays LL(1), and lambdas have bodies of several lines, which ended helpers
written only to name an intermediate value. A block is a node that an
editor can select and fold.

Braces, as in Ori, would clash with records: `{x}` puns a field.
Parentheses already group, and after the first expression the next token
says whether they are a grouping, a tuple or a block. Layout, a line at
column 0 as an item, is ruled out by the [syntax](syntax.md) goals.

The cost is a `)`, in practice a line, on every body of several lines: 536
of about 3,165 clauses when blocks were built. A missing `)` can run far,
so an unclosed block is reported at its `(` where a line in it reaches a
clause's `->` or a signature's `:`. One meaning changed: inside
parentheses, `(a` then `-b` on the next line is two lines, where it had
been `a - b`.

### Why does a block ending in no value return `{}`?

So a block whose last line is a binding or a leaving line needs no `{}`
line after it, as Rust's block ending in a statement returns `()`. The cost
is that a body ending in a binding by mistake is a type mismatch where its
result is used, not an error at the line. The mismatch notes that such a
block returns `{}`, and points at its last line.

## History

- **2026-09-29:** blocks were built, replacing bodies grouped by a pass
  after parsing.
- **2026-10-07:** the leaving line built as `expect condition else …` lost
  its keyword. `=` came to bind a name from there on, where binding a name
  twice had been rejected since 10-05.
- **2026-10-11:** a pattern came to bind a name already in scope, which had
  been rejected since 10-05.
- **2026-10-14:** `is` with arms superseded the `when` draft of 10-01, which
  was never built.
- **2026-10-16:** an arm's value came to follow `then`, not `->`, and an arm
  may return early.
- **2026-10-18:** a block ending in a binding or a leaving line came to
  return `{}`, where it had been rejected.
- **2026-11-10:** with loops removed, binding from there on became
  shadowing.
- **2026-12-06:** a name written twice in a pattern came to be rejected,
  where it had compared. A clause or arm that cannot run came to be
  rejected, where it had been left to a linter. A binding that nothing
  reads came to be a warning, where binding again unread had been an error.
- **2026-12-07:** conditions came to be written one way: `then` after a
  guard, shared heads, no `else if`, and parentheses around a nested `if`.
- **2026-12-08:** `return` as one of a condition's results was removed, a
  day after a value's `if` gained it; an arm's guard had taken one since
  10-16. An early return has one spelling, and no value hides control flow.
- **2026-12-14:** a built list came to take elements after the rest,
  `[a, *xs, b]`, and several spreads, `[a, *xs, b, *ys]`. A list pattern
  keeps one `*`, since two could split a list more than one way.
- **2026-12-14:** a lambda's parameter came to name the whole value it
  destructures, `|f is Finder(s)|`, as a clause's parameter could. A
  line's binding still cannot.
- **2026-12-18:** a `?` in an arm's guard came to be rejected, as one in a
  clause's guard was, and as an effect in either is
  ([effects](effects.md#history)).

## Related

- [Iteration](../iteration.md): walks, and why there are no loops
- [Effects](effects.md): effects in tests, and how a test destructures a
  value containing a file
- [Tags](../values/tags.md): rows, and how coverage closes them
- [Lints](../../compiler/lints.md): the choices between forms left to a linter
