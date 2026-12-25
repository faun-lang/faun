# Computation

What a Faun program means. Four rules cover it:

1. **Strict.** Arguments are evaluated before a call, and lines in order.
   Only `if`, `is`, clauses, early returns, and `&` and `|` on `Bool` choose
   what runs.
2. **Pure.** A definition whose name does not end in `!` computes a result
   and does nothing else. Nothing changes in place.
3. **A pure result nothing needs may be left out,** and an
   [effect](effects.md) never is.
4. **A call in tail position replaces its caller,** so repetition is
   recursion, to any depth.

The language promises meaning, not speed: nothing here or in the standard
library's documentation is a claim about running time.

## Loops that never end

A recursion that never ends is a hang. A program may do that. It is not an
error and not undefined: the compiler never treats one as impossible, and
never turns one into something else.

**An effect that depends on a loop never runs unless the loop ends.** An
effect depends on a loop in three ways, and each is sure to hold it back:

- **By a test.** `if approved(x) then launch!()` launches only once
  `approved(x)` has ended, even where the compiler can tell what it would
  return.
- **By a value.** An effect runs only once the values it is passed are
  computed.
- **By a `!` call.** It is never left out, whether or not it does anything. A
  pure call whose result is unused may be, even one that never returns. To stop
  a program for good, write

  ```ruby
  halt! : {} => []
  halt!(_) -> halt!({})
  ```

Coming first is not enough. A pure result holds back only what uses it: the
compiler may compute it later than it is written, or not at all where nothing
needs it. So `_ = approved(x)` is no guard, and a line printed after
`total = sum(xs)` but before `total` is used may appear though the sum never
ends. Nor is a test whose arms are the same a guard, or a pattern that always
matches and whose fields go unread. In `xs.map(f).any(test)`, `f` may never
run on the elements after the one that settles the result, so a hang there
holds nothing back. Do not rely on either outcome.

A hang may also come earlier than it is written:

- **Before the end of the read it follows.** Pure work on the lines that
  `read_lines!` returns may be done while they are read. A line whose work
  never ends, or runs out of stack, may then stop the program before an error
  further down the input is reported. Work is never done early past any other
  effect, so a line already printed is out.
- **In a [constant](#constants)** that only another path reads.

## What the compiler may assume

- **What it finds out about a loop's result holds if the loop ends.** It may
  use that to simplify what reads the result. It may not use it in place of
  the loop. A loop whose needed result it replaces by what it knows still
  runs, unless it can be seen to end, because each call has a shorter list or
  a smaller number.
- **Pure work may be shared, done later,** as late as its first use, or left
  out where nothing needs it.
- **Pure work may not move past a condition that guards it.** In
  `if n > 0 then f(n - 1)`, the condition is what makes `f` end. Nor may it
  move ahead of an effect it follows, but for the one read above.
- **It never assumes that a loop ends** because it has no effects, as C++
  does. That would let the code after an endless loop run.

## Constants

A definition with no parameters is a value, evaluated at most once in a run
wherever it is named, or once for each type if its signature has variables. A
table may be named inside the walk that reads it. A constant only some paths
read may still be evaluated on the others. Give the definition a parameter
where that matters. An expression inside a function is no constant: on a path
that does not reach it, it never hangs.

A value that needs itself, directly or through other values, is an error.
Where a function is passed the value, or a branch reads it, there may still be
a result, so it is accepted, and hangs where there is none.

## Tail calls and repetition

There are no loops. A walk is one of three things:

- **A list's own method,** `map`, `keep_if`, `any`, `find`, `zip`.
- **A fold.** `try_fold` stops at the first `Error`. A plain `fold` also stops
  reading in [the shapes the compiler recognizes](../../src/barb/README.md#the-schedule),
  which is an optimization and not a promise.
- **A function calling itself,** with a clause for each case.

A call is in tail position when its result is its caller's, unchanged: the
last expression of a body, a branch of an `if`, an arm, the right side of
`&` or `|` on `Bool`, or the value of a `return`. Any number of these run in
a row, between any functions, on every target.

`x + summed(xs)` is not a tail call. Such a recursion may be deep, and the
language does not say how deep.

A worklist is a list: read the front, and add after the rest for breadth
first or before it for depth first. A walk inside a walk returns its state
beside what it found.

## Skipping the right side

On `Bool`, the operators `&` and `|` evaluate their right side only where
the left has not decided. This is promised, and code relies on it:
`even(n) -> n == 0 | odd(n - 1)`. The methods `and` and `or` are ordinary
calls and evaluate both sides, as the operators do on any other type.

## Why no loops?

One way to repeat. Faun had `for`, `while`, `break` and `continue` for a
month in 2026. Two programs written both ways, an assembler and a graph
library, came out as short with recursion, ran the same instructions, and
read better wherever a walk destructures values. Loops cost six keywords and
some 1,700 lines of name resolution.

The cost of having none is a function and a signature for each walk, with
every carried value named, and a pair returned from a nested walk.

`List.fold_until`, whose step chose to stop, was also removed: its one
advantage was a promise of speed.

## Why is termination not checked?

Ori, which Faun began from, rejected any function it could not prove
terminates. Faun kept that until September 2026.

- **It rejected correct programs.** A graph walk ends because the set of
  nodes seen is bounded, union-find because parents point down, a search
  because an answer exists. None shows in an argument's size, so programs
  carried step limits, and a limit one too small turned a hang into a wrong
  answer.
- **It was slow and large:** 2,315 lines, and 8 to 41% of checking time.
- **The optimizer did not need it.** Where it replaces the result of a loop, it
  [looks for a reason that one ends](#what-the-compiler-may-assume), and
  keeps the loop where it finds none. That costs little: with no such proof
  at all, one of the 411 images we compared would differ.

The cost is that recursing on a list instead of its rest hangs when run, and
that the compiler may not move work onto a path that did not have it. `&`
and `|` have to promise their order. A marker, `partial`, would keep the
checker and add a word, and an inferred effect for divergence would keep the
checker too.

What would reopen it: an analysis that needs nothing written for worklists
and is fast, or an optimization that matters and needs termination.

## Why strict, and not lazy?

A lazy value keeps what it reads alive and is freed at no point the compiler
can see, so counting and writing in place ([memory](../memory.md)) would not
work. Fusion recovers most of what laziness is for. The cost is that there
are no infinite lists, and a pipeline that does not fuse builds its lists.

## Why evaluate a constant once?

CRC-32's table, named inside the byte walk, was once built for each byte,
500 times slower than a table passed down by hand, and nothing in the source
showed it.
