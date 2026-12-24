# Computation

What a Faun program means. Four rules cover it:

1. **Strict.** Arguments are evaluated before a call, and lines in order.
   Only `if`, `is`, clauses, and `&` and `|` on `Bool` choose what runs.
2. **Pure.** A definition whose name does not end in `!` computes a result
   and does nothing else. Nothing changes in place.
3. **A pure result nothing needs may be left out,** and an
   [effect](effects.md) never is.
4. **A call in tail position replaces its caller,** so repetition is
   recursion, to any depth.

The language promises meaning, not speed: nothing here or in the standard
library's documentation is a claim about running time.

## Unneeded work

A value is needed where it reaches an effect or decides a needed match. The
compiler may skip any other pure work, even work that would never have
returned. So a program that binds a hanging call to an unused name may print
its next line or may hang. Do not rely on either.

The rule permits skipping only. What the compiler knows of a result holds
once the call has returned, so a call whose result it can tell in advance is
skipped only where the call is known to return. An endless recursion is a
hang, never a miscompile.

## Constants

A definition with no parameters is a value, evaluated at most once in a run
wherever it is named. A table may be named inside the walk that reads it. A
constant only some paths read may still be evaluated on the others. Give the
definition a parameter where that matters. An expression inside a function is
no constant: on a path that does not reach it, it never hangs.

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
- **The optimizer did not need it.** Fusion and pruning only skip work, which
  rule 3 allows. Where the compiler can tell a call's result in advance, it
  drops the call only if some count or list goes down at every step. Anything
  else is kept, though it may well end. That costs little: with no such proof
  at all, one of the 411 images built from `eval/` would differ.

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
