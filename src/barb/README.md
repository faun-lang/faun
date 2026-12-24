# Barb

Barb is Faun's main IR, where GHC's Core would be: first-order, monomorphic,
in A-normal form, with values and no memory. Types are still constructors,
iteration is still recursion, and a list is still a list, so the patterns
worth optimizing are easy to find.

```
body ::= (x = expr)* expr         bindings, then the result

expr ::= x                        a local
       | Ctor(x*)                 a saturated construction
       | value                    a literal
       | name(x*)                 a saturated call of a definition
       | match x { arm* }         an arm per constructor, in order

arm  ::= Ctor(x*) -> body         fields bound as the next locals
```

## The rules every pass keeps

- **Values only.** There is no identity, address or layout. A value may be
  copied, shared or rebuilt, and a program cannot observe which.
- **A definition without a body is computed by the target.** If its name
  ends in `!`, the call is observable: its order, its count and its paths
  are kept as written. A function that reaches one is observable too. There
  is no world value.
- **Everything else is pure.** Pure work may be moved, or left out where
  the source does not need it, even if it would never have returned. Nothing
  is ever concluded from a call having returned.
- **A range holds once a call has returned.** One that replaces a read of the
  result leaves the call unread but needed, so machine IR drops a call only
  where `Facts::returns` knows that it returns.
- **A pass does no more work on any path than its input did.** This is an
  aim under budgets, not a promise to the frontend.
- **A call of an uninhabited type fits an arm of any type.**
- **One entry.** What it does not reach is dropped, and only its parameters
  and the results of routines come from outside. A library has no entry, so
  it never becomes Barb.

The frontend must pass a complete program, with no function values, no type
variables, and every match exhaustive. Validation checks structure, not
types.

## Recognized, not blessed

Barb has no built-in numbers, lists or strings. It works out what a
definition computes from its code, never its name, and records it as a fact:
arithmetic on naturals, walks of a sequence, rotations and bit counts, tree
builders and readers. A program's own counting type runs as `Nat` does.

- **The definition keeps its body,** which is its meaning. The fact lets a
  pass fold the call and a target use an instruction. A miss costs speed.
- **Recognition reads no target,** so every target is told the same.
- **Float routines are matched by a hash of their code**
  ([floats](../../docs/ranges.md#floats)).

`Facts` and `TypeShape` list what is recognized. `optimize` is the one way
in, and returns the program with its facts.

## The schedule

One fixed list of passes, run once, with no switches: `faun emit barb f.fn
--after help`. They shape the program, remove list work, fold what is known
and tidy up. [Ranges](../../docs/ranges.md) are read at the end.

What a program gains:

- **A list built by one walk and read once by another is never built.** Nor
  are lines read and folded once, a list reversed and read once, one read only
  by position and length, or a literal that is only compared.
- **A fold stops** when its result can no longer change, in three shapes:
  the step matches the state first and returns it unchanged; a chain of `&`
  or `|` starts with the state; or a test that ignores the state returns the
  state or one constant.
- **A list of one short length is a record of its elements,** a row, where
  every value a parameter, a result or a field is given has that length. A
  walk over a row, or one that builds a row in a known number of rounds, is
  written out.
- **A value one match builds and the next destructures is never built,**
  such as a `Result` a call returned.
- **Bytes read and joined to a list are read after that list,** not into a
  buffer that the join then copies.
- **A constant is evaluated once,** at compile time within a budget, or
  before what reads it.
- **A function that adds to its own result,** `x + summed(xs)`, carries a
  running total, where all the operations are sums, products, or one bitwise
  operation.
- **A recursion that branches makes fewer calls.** Where one round calls
  itself twice, each call first asks whether what it is passed is a leaf, and
  returns what a leaf returns. A recursion on numbers is also written into
  itself a few levels deep, where the target has room for it.

## Why

- **Why is a type shaped as a list sometimes made a chain first?** Every
  list operation is recognized by that shape and stored as a buffer, so a
  program that extends a value it still uses would copy it at each step.
  Only a type nothing reads as a list qualifies ([memory](../../docs/memory.md)).
- **Why does a loop look at its helpers again after simplifying?** A helper
  is priced early by code that folds away later. Only innermost loops do
  this: elsewhere it grew programs and made nothing faster.
- **Why derive facts again in each pass?** A rewrite can make them false.
  Only recognition is cached, since a rewrite keeps what a body means.
- **Why evaluate an element where it is read only sometimes?** It must not
  run more often than building the list ran it. So the reader must count up
  through positions, once each, and be the list's only reader.
- **Why copy a recursive definition for a known argument?** Inlining stops
  at recursion, and most readers of lists recurse. A copy is kept only where
  it decides a match and stays small.
- **Why does a walk that returns the type it takes apart keep its calls?**
  Asking about a subtree at the call reads it there and again in the walk,
  so an insert into a tree could no longer update a node in place.
- **Why does Barb choose the list a read fills?** Machine IR sees a read,
  then a copy onto a list with later uses. Barb sees the join, makes those
  uses slices of the result, and so makes the read the list's last use.
  Machine IR still decides whether it fills in place.
- **Why not LLVM's design?** LLVM makes a frontend choose a layout before
  the target is known, needs alias analysis for its pointers, and has
  undefined behavior. Barb has none of the three.
