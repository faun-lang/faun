# Computation

These rules decide what a Faun program computes and which effects it runs:

1. Evaluation is strict. Arguments are evaluated before a call, and lines in
   order. Only `if`, `is`, clauses, early returns, and `&` and `|` on `Bool`
   choose what runs.
2. A definition whose name does not end in `!` is pure: it computes a result
   and has no effects. Values never change in place.
3. The compiler may leave out a pure computation if nothing needs its result.
   It never leaves out an [effect](effects.md).
4. A call in tail position replaces its caller, so a function can repeat work by
   calling itself, to any depth.

Neither the language nor the standard library's documentation promises anything
about running time.

## Loops that never end

A program may contain a recursion that never ends, called a hang here. It is not
an error or undefined behaviour. The compiler never treats one as impossible,
and never turns one into something else.

An effect that depends on a loop runs only if the loop ends. It can depend on
the loop in three ways:

- Through a test. In `if approved(x) then launch!()`, `launch!` runs only once
  `approved(x)` has ended, even where the compiler can tell what it would
  return.
- Through a value. An effect runs only once the values it is passed are
  computed.
- Through an earlier `!` call. The compiler never leaves out a `!` call, whether
  or not it does anything. It may leave out a pure call whose result is unused,
  even one that never returns. To stop a program for good, write

  ```ruby
  halt! : {} => []
  halt!(_) -> halt!({})
  ```

Writing a pure computation before an effect is not enough, because only code
that uses the result has to wait for it. The compiler may compute the result
later than it is written, or not at all where nothing needs it. So
`_ = approved(x)` is no guard. A line printed after `total = sum(xs)` but before
`total` is used may appear even if the sum never ends. A test is no guard either
if all its arms are the same, or if its pattern always matches and the fields it
binds are not read. In `xs.map(f).any(test)`, `f` may never run on the elements
after the one that settles the result, so a hang there may not stop the program.
Do not rely on either outcome.

A hang may also come earlier than it is written:

- Pure work on the lines that `read_lines!` returns may be done while they are
  read. If the work on a line never ends, or runs out of stack, the program may
  then stop before it reports an error further down the input. Work is never
  done early past any other effect, so a line that the program had already
  printed is still written.
- A [constant](#constants) may be evaluated, and hang, on a path that doesn't
  read it.

## What the compiler may assume

- A fact about a loop's result holds only if the loop ends. The compiler may use
  the fact to simplify the code that reads the result. If it replaces a result
  that the program needs with a known value, the loop still has to run, unless
  the compiler can see that it ends because each call has a shorter list or a
  smaller number.
- Pure work may be shared, delayed until its first use, or left out where
  nothing needs it.
- Pure work may not move past a condition that guards it. In
  `if n > 0 then f(n - 1)`, the condition is what makes `f` end. Pure work may
  not move ahead of an effect it follows either, except for `read_lines!` as
  described above.
- The compiler never assumes that a loop ends because it has no effects, as C++
  does. That would let the code after an endless loop run.

## Constants

A definition with no parameters is a constant. It is evaluated at most once in a
run wherever it is named, or once for each type if its signature has variables.
So a recursive function can name the table it reads, and the table is built only
once. A constant that only some paths read may still be evaluated on the others.
Give the definition a parameter where that matters. An expression inside a
function is not a constant, so it can't hang on a path that does not reach it.

A value that needs itself, directly or through other values, is an error. The
compiler accepts it if the value is only passed to a function or read in a
branch, because there may still be a result. If there is none, the program
hangs.

## Tail calls and repetition

Faun has no loops. Repeat work in one of three ways:

- Call a list's own method, such as `map`, `keep_if`, `any`, `find` or `zip`.
- Use a fold. `try_fold` stops at the first `Error`. A plain `fold` also stops
  reading in [the shapes the compiler recognizes](../../src/barb/README.md#the-schedule),
  but that is an optimization, so don't rely on it.
- Write a function that calls itself, with a clause for each case.

A call is in tail position when its caller returns its result unchanged. It can
be the last expression of a body, a branch of an `if`, an arm, the right side of
`&` or `|` on `Bool`, or the value of a `return`. A program can make any number
of tail calls in a row, between any functions, on every target.

`x + summed(xs)` is not a tail call. Such a recursion may be deep, but the
language does not say how deep.

Use a list as a worklist. Read the front, and add new elements after the rest
for breadth first or before it for depth first. When one recursive function
calls another inside it, the inner one returns the updated state together with
what it found.

## Skipping the right side

On `Bool`, the operators `&` and `|` evaluate their right side only where
the left has not decided the result. The language promises this, and code relies
on it: `even(n) -> n == 0 | odd(n - 1)`. The methods `and` and `or` are ordinary
calls and evaluate both sides, as the operators do on any other type.

## Why no loops?

Recursion is then the only way to repeat. Faun had `for`, `while`, `break` and
`continue` for a month in 2026. Two programs written both ways, an assembler and
a graph library, came out as short with recursion, ran the same instructions,
and read better wherever a function destructures values as it goes. Loops cost
six keywords and some 1,700 lines of name resolution.

The cost of having none is that each repetition needs a function and a
signature, with every carried value named. A nested one has to return a pair.

`List.fold_until`, whose callback chose when to stop, was also removed. Its one
advantage was a promise of speed.

## Why is termination not checked?

Ori, which Faun began from, rejected any function it could not prove
terminates. Faun kept that until September 2026.

- It rejected correct programs. A graph search ends because the set of
  nodes seen is bounded, union-find because parents point down, and other
  searches because an answer exists. The size of an argument shows none of this,
  so programs carried step limits. A limit that was too small turned a hang into
  a wrong answer.
- It was slow and large: 2,315 lines, and 8 to 41% of checking time.
- The optimizer did not need it. Where it replaces the result of a loop, it
  [looks for a reason that the loop ends](#what-the-compiler-may-assume), and
  keeps the loop where it finds none. That costs little: with no such proof
  at all, one of the 411 images we compared would differ.

Without the check, a function that recurses on a list instead of its rest hangs
when it runs. The compiler may not move work onto a path that did not have it,
and `&` and `|` have to promise their order. A marker, `partial`, would keep the
checker and add a word. An inferred effect for divergence would keep the checker
too.

We would check termination again if an analysis were fast and needed nothing
written for worklists, or if an optimization that matters needed termination.

## Why strict, and not lazy?

A lazy value keeps what it reads alive, and the compiler can't see when it is
freed. Counting references and writing in place ([memory](../memory.md)) would
not work. Fusion recovers most of what laziness is for. The cost is that there
are no infinite lists, and a pipeline that does not fuse builds its lists.

## Why evaluate a constant once?

A CRC-32 program named its table inside the function that reads each byte. The
table was once built again for each byte, which was 500 times slower than
passing it as an argument, and the source didn't show why.
