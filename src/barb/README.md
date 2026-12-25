# Barb

Barb is Faun's main IR, with the same role as Core in GHC. It is first-order,
monomorphic and in A-normal form, and it describes values without saying how
they are stored. Types are still constructors, iteration is still recursion,
and a list is still a list, so the patterns worth optimizing are easy to find.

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

- Values have no identity, address or layout. A pass may copy, share or
  rebuild a value, because a program can't observe the difference.
- The target computes a definition that has no body. If its name ends in `!`,
  its calls are observable: a pass must keep their order, how often they run
  and the paths they are on. A function that can reach such a call is
  observable too. The IR has no world value to order the calls.
- All other work is pure. A pass may move it, or remove it if the source
  doesn't need the result, even if it would never have returned. So no pass
  may rely on a pure call having returned.
- The range of a result is true only once the call has returned. If a pass
  uses the range instead of reading the result, the call looks unused but is
  still needed. Machine IR therefore drops an unused call only if
  `Facts::returns` shows that it returns.
- A pass should do no more work on any path than its input did. The budgets
  allow exceptions, so the frontend can't rely on it.
- A call whose result type has no values can be the body of an arm of any
  type.
- A program has one entry. Definitions it doesn't reach are dropped. Values
  enter the program only through the entry's parameters and the results of
  routines. A library has no entry, so it never becomes Barb.

The frontend must pass a complete program, with no function values, no type
variables, and every match exhaustive. The validator checks that each call and
construction has the right number of arguments, that every local is bound, and
that each match has all its arms. It doesn't check types.

## Recognized, not blessed

Barb has no built-in numbers, lists or strings. For example, `+` on `Nat` is
a recursive function, and Barb infers from its body that it is addition. It
also recognizes other arithmetic on naturals, operations on sequences,
rotations, bit counts, and functions that build or read trees. The names of
the definitions don't matter, so if a program defines its own counting type,
its arithmetic can run as fast as `Nat`'s.

A recognized definition keeps its body, which still defines what it computes.
Barb records the operation as a fact, which lets a pass fold the call and a
target use an instruction. If Barb doesn't recognize a definition, the program
gives the same result but may run slower. Recognition doesn't depend on the
target. Float routines are matched by a hash of their code
([floats](../../docs/ranges.md#floats)).

`Facts` and `TypeShape` list what is recognized. Call `optimize` to run the
passes. It returns the program with its facts.

## The schedule

The passes run once, in a fixed order that `faun emit barb f.fn --after help`
prints. There are no options to turn one off. They remove intermediate lists,
fold known values and clean up. The [ranges](../../docs/ranges.md) of numbers
are computed at the end.

The passes make these improvements:

- If one function builds a list and another reads it once, the two are
  combined and the list isn't built. The same goes for lines that are read and
  folded once, a list that is reversed and read once, a list that is read only
  by position and length, and a literal that is only compared.
- A fold stops early once its result can no longer change. Barb finds this if
  the step first matches the state and returns it unchanged, if the step is a
  chain of `&` or `|` that starts with the state, or if the step tests
  something else and returns either the state or one constant.
- If one match builds a value, such as the `Result` of a call, and the next
  match destructures it, the value isn't built.
- If a program reads bytes and joins them to a list, the bytes are read
  directly onto the end of the list, which saves a copy.
- A constant is evaluated once. If that takes too long at compile time, the
  program computes it before the code that reads it.
- If a function calls itself twice in one round, or from a loop, a test for a
  leaf is put before each call. A leaf's result is returned directly, and only
  other values need the call. If the function works on numbers and the target
  has room for the code, it is also inlined into itself a few levels deep.

A function that adds to its own result, such as `x + summed(xs)`, becomes a
loop with a running total later, in machine IR. Every step must use the same
operation: a sum, a product or one bitwise operation.

## Why

- **Why is a type shaped as a list sometimes stored as a chain?** A type of
  this shape is normally stored in a buffer, like a `List`. If a program
  extends a value that it still uses, it would copy the buffer at each step.
  A chain of cells shares the rest instead. Barb chooses it only for a type
  that no list operation reads ([memory](../../docs/memory.md)).
- **Why does a loop consider inlining its helpers again after simplifying?**
  The first decision counts code that later folds away, so a helper can look
  too large. Only innermost loops do this, because elsewhere it made programs
  larger and none of them faster.
- **Why does each pass derive its facts again?** A rewrite can make a fact
  false. Only recognition is cached, since a rewrite doesn't change what a
  definition computes.
- **Why is an element sometimes evaluated only where it is read?** This
  avoids building a list that is read only by position. An element must not
  be evaluated more often than before, so the list must have a single reader
  that counts up through the positions and visits each one once.
- **Why copy a recursive definition for a known argument?** A recursive
  definition can't be inlined, and most functions that read lists are
  recursive. A copy is kept only if the known argument decides a match and the
  copy is small.
- **Why does a recursion that returns the type it destructures keep its
  calls?** Testing for a leaf before the call would read the subtree there and
  again inside the call. An insert into a tree could then no longer update a
  node in place.
- **Why does Barb choose the list that a read appends to?** Machine IR only
  sees a read followed by a copy onto a list that is used again later. Barb
  can replace those later uses with slices of the joined list, which makes the
  read the last use of the original list. Machine IR still decides whether to
  write in place.
- **Why is Barb so different from LLVM IR?** With LLVM, the frontend has to
  choose a layout before the target is known, passes need alias analysis for
  pointers, and some operations have undefined behavior. Barb avoids all
  three.
