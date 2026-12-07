# Barb

Barb is Faun's main IR. It sits where GHC's Core does, between the frontend
and machine lowering, but it is smaller: first-order, monomorphic, and in
A-normal form, with no lambdas, type abstraction or laziness. Five
expression kinds:

```
body = let x = expr ...; expr
expr = x                                   a local
     | C(x...)                             a construction
     | static k                            a known value
     | f(x...)                             a call
     | match x { C(x...) => body, ... }    one arm per constructor
```

- Locals are immutable de Bruijn levels.
- Calls and constructions are saturated.
- Arguments and match scrutinees are locals.
- Constructor fields become the next locals in an arm.
- A function has a body, or only a declaration that the target implements.
  Effects are declarations.
- Programs reaching Barb are well-typed and exhaustive. They need not stop.

Barb keeps the high-level shape of a program: types are still constructors,
loops are still recursion, a list is still a list. That is what makes
patterns easy to find. The [README](../../crates/barb/README.md) is
the full contract.

## Nothing is blessed, only recognized

Barb has no built-in integers, lists or strings. A number is recursion over
constructors, and `Bool` is a two-constructor type like any other. Barb
finds what a definition computes from its equations, never its name, and
records it as a fact:

- arithmetic: add, multiply, monus, divide, modulo, bitwise and/or/xor,
  power, rotation
- bit counts: ones, trailing zeros, leading zeros, at a word's width
- sequences: length, reverse-onto, prepend, append, drop, take, replace
- floats: add, subtract, multiply, divide, square root, comparison
- enumerations: each case to its place among them, and back

A recognized definition keeps its body. The body is the meaning; the fact
lets later passes fold the call and lets a target use one instruction for
it. A target without the instruction walks the body.

Floats are recognized by their code. No equation shows that a routine
walking bits rounds as IEEE 754 does, so Barb doesn't try. It knows the
standard's float routines by fingerprint: a hash of a definition's code and
everything it calls, after canonicalizing, with no names in it. If a
definition's code is the standard's `add`, it is IEEE add. The frontend
says nothing, and `just bless` rewrites the table when the standard
changes.

Bit counts are recognized by shape, as rotation is: a definition taking a
word is read as arithmetic modulo its width, and its terms are matched
against Hacker's Delight's branch-free count and the two counts of zeros
built on it. Every count is recognized on every target, and the
definition is kept whole: a machine with the instruction writes it, and
one without writes the same arithmetic where the count is asked, shifts
and masks summed by a product on a wide word and by shifting on a narrow
one. A count spelled another way, such as a loop clearing bits, runs its
body.

An enumeration is held as the place of its case. So a definition answering
each case's place, `index(A1) -> 0`, `index(B1) -> 1` and on, returns what
it was passed, and one going back, `at(0) -> A1` and on to `at(_) -> H8`,
does after one comparison, or none where the number is known to be small
enough. Each is recognized by running its body on every case, for
enumerations of eight cases or more: a match on fewer is better seen where
it is called.

What is recognized of a definition turns on its code alone, never on the
target. So the frontend API is just the program: types, functions, the
entry, and which declarations the target provides. What Barb is told of
the target comes from the machine tier when it optimizes the program for
one: what the routines answer and the entry is passed, how long a list can
be, and how wide a word is.

Every program has exactly one entry, and every optimization is rooted
there: what it doesn't reach is dropped, and only its parameters and what
its routines answer come from outside. A library has no entry, so it stops at the frontend's checks and
never becomes Barb.

## Facts about data

Barb classifies each type's shape: unit, wrapper, product, natural,
sequence, enumeration, general sum, and so on. With that it derives value
ranges, sequence lengths, small affine summaries, and purity.

Barb does not choose representations. Machine IR does, using these facts
and the target's capabilities: a natural known to fit 8 bits is a byte, a
sequence is a buffer, a product is flattened into its fields. A program
can't observe which it got.

## Passes and facts

A pass takes a Program and rewrites it in place. The output is always plain
Barb.

Facts are not passed from pass to pass. A pass asks for them when it needs
them, derived from the program as it stands. Only recognition is cached on
the Program, because rewriting a body keeps what it means. Expression IDs
change on rewriting, so `optimize` returns the program it made with its
facts as one `Optimized`, which nothing rewrites again.

What a value the program builds can be is evaluated from the code that
builds it, a constructor's fields from every place the program builds one.
What a value from outside can be, what a routine returns or the entry is
passed, is what the target says of that value and nothing more: no field
is said to hold anything everywhere. So bytes read from a file are bytes
because the routine reading them says so, and a byte the program builds is
one because its arithmetic is taken modulo 256.

Ranges are read only once the schedule is done. Read inside it, before
simplifying, to write a comparison they decide as its answer, they cost
compiling as much again on the programs with the most to range, for no
program measurably faster; and a remainder they call redundant is often
what kept its number that small, which analysis could no longer see once
it were written as the dividend.

Barb handles what it can prove at its level: list identities and fusion,
recognized arithmetic, known values, lengths and ranges. Storage reuse,
reference counts and word widths belong to machine IR. Instructions and
registers belong to the target.

## The schedule

`optimize` runs a fixed list of stages once, in this order. There are no
switches. A sweep goes first, so nothing the entry never reaches, such as
the expectations beside an application, is worked on.

Shape the program:

1. **Canonicalization.** Substitute aliases, take records apart once, and
   take decided matches, in every body before recognition and again after
   it. Recognition sees code as it comes to, not as the frontend wrote it,
   and inlining prices helpers fairly.
2. **Swapping.** A walk taking one element out of a list and leaving
   another, as `List.swap` is written, becomes a read and a replacement of
   it, which walk nothing. The walk uses each element once, so it may be
   written over values that cannot be copied, such as open files.
3. **Building forward.** A walk like `map` builds its list front to back,
   so its recursive calls are tail calls.
4. **Descent.** A definition taking two numbers down together becomes its
   base cases on their differences, so it stops recursing.
5. **Constants.** A definition taking nothing that does work is folded
   where the budget allows, left alone where it is named once in a
   definition made at most once, so inlining can fuse it with its reader,
   and otherwise evaluated once in the entry and passed to every
   definition reaching it as a parameter. A walk naming a table then reads
   it rather than building it every round
   ([computation](../computation.md#a-constant-is-worked-out-once)).
   First, in a definition that may run more than once, a call whose
   arguments are all known where it is written, returning a structure
   rather than a number or a list, is lifted with the closed calls it
   reads into a constant of its own, two copied alike being one, so a
   pattern compiled where it is matched is compiled once. A call handing
   a helper such arguments goes to a copy of it with them evaluated in
   its body, made only where reading the helper with them taken as known
   shows something to lift.
6. **Inlining.** Copy helpers into their callers, keeping one loop breaker
   per cycle. Mutual recursion becomes self-recursion. Arithmetic
   identities apply here too.

Remove list work:

7. **Fusion.** A list built by one walk and read once by another is never
   built. The building walk may walk a number down rather than a list, as
   `List.range` does, and may push one value every round from either end,
   as `List.repeat` does, and building front to back may stop before its
   list ends, as `zip` stops where its second list does; a chain written
   inside a fused walk's step, as a recursion through `map` writes one, is
   fused there too. So `List.range(n).fold(...)` is one loop counting up,
   and so is `xs.zip(ys).map(f).sum()`, with `ys` built. The reading walk
   may hand the rest of the list to another walk rather than itself, and
   a match taking the list apart reads it as a walk of its own does, so
   `[first, *rest] -> rest.fold(first, f)`, as `min` and `max` are
   written, reads what the list was made of with nothing built.
8. **First element.** A list read only for its first element, such as a
   search, stops once it has it.
9. **In place.** A walk rebuilding a list element for element becomes
   indexed replacements, which lowering can do in place on an unshared
   buffer.

Fold what is known:

10. **Simplification.** Callee-first constant folding, identities, and
    sharing repeated calls, so a caller sees its callees' returns. What
    follows a match of one arm continues inside it, however deep the match
    is nested in others of one arm, so a call evaluated there is shared
    with the rest of the body: a map lookup then an update hashes the key
    once. A construction, a match, or a call of a pure definition the same
    as one still in scope is shared too, so the update finds the key's
    slot once, unless it builds a structure holding itself: two trees
    written are two trees built.
    Then a list a counting walk builds, `List.range(n).map(f)`, passed to a
    definition reading it only by its length and by what dropping a
    position leaves, goes to a copy taking what the walk was passed: the
    length is the count, and position `i` holds `f` evaluated at `i` where
    `i` is below it, and nothing where it is not, as the list built does.
11. **Choices made once.** A walk passed a case it never changes, calling
    something that only matches on it, is written for each case with that
    case's arm in it, and asks which it is before it starts.
12. **Specialization.** A construction nothing but one call reads, passed
    to a definition that destructures it, goes to a copy of the definition
    taking its fields, where simplifying the copy decides a match: so
    `key == [grey]` compares without building `[grey]`. Then copy a loop
    for each known value its callers pass, where that decides a match,
    hold a value every caller hands alike however far down a chain of
    definitions it is passed, and simplify again.
13. **Joining rounds.** Inline again where specializing left two
    definitions calling each other, so the loop calls itself.

Tidy up:

14. **Unread parameters.** A parameter nothing reads is passed the
    caller's own in place of what was evaluated for it.
15. **Sweep.** Drop definitions the entry doesn't reach.
16. **Cleanup.** Drop unused pure work, move work into the one arm that
    reads it, work a pure read of a list out before an earlier write of it,
    and empty an element read out before it is written back changed, so
    each write can be in place, and compact the term arena.

For the target:

17. **Counted walks.** Where the target gives a word, a counted walk passed
    numbers no wider than half a word is split from a copy passed only
    those, so the copy's numbers are narrow; on a word of 32 bits or more a
    walk holding a list is split too, and a front a counted walk builds is
    written over what follows it. Then each family of lists of numbers is a
    type of its own, and the facts are evaluated.

Pure work can be dropped or moved freely. Calls reaching a declaration are
effects and keep their order, count and path.

## Rationale

### Why is a range built front to back?

`List.range(n)` was built from the end, `range_into(n, [])` pushing each
count left in front, and fusion reads only a walk handing elements in the
order a reader takes them. Built front to back, an element for each step
down what is left, `range` is a producer like `map`, and a fold reading it
reads each element as it is made. Its elements are still bounded by
`count`: a count kept beside a walk down what is left never passes what
the two start as together
([counting](../../crates/barb/src/counting.rs)).

`List.repeat` was left building from the end. Front to back, evaluating
a known repeat at compile time appends to a list a walk at a time, which
cost a third more compiling for inflate's table of zeros; and a walk
pushing the same value every round builds the same list from either end,
so fusion takes it as it is.

### Why work out an element where it is read?

A list read by position, `xs.get(i)` walking `i` up to `xs.len()`, held
every element at once to read each one once: on x86-64 nine times the
memory of the same sum written as a fold, which fusion never builds. Its
copy reads no list. An element is evaluated where it would have been
read, and never more often than building the list worked it out: the
reader must read one position a step, a position it counts up by a known
number each time it iterates, or one position at most without going
round, and the list must be read by that one call alone. So a table built
once and looked up many times, `crc32`'s, is built as it was; and a list
read at a position not counted up, read from its end, or passed to
anything else as well is built.

### Why copy a definition for a construction rather than inline it?

`equals` calls itself, so inlining stops at it, and a recursion over a
list is what most definitions taking a list apart are. A copy taking the
construction's fields is what inlining one round would leave, with the
rest of the recursion still the original's. Each copy's own calls are read
again, so a literal of three elements takes three copies, one for each
element, and the last forwards the known empty end.

The cost is size. A copy is kept only where it decides a match, only for a
body that may run more than once, since one run once builds its
construction once, and only where a copy for each constructor of the
construction copies no more than inlining copies of one callee. md5's
four-word digest flattened through `flat_map` would take four copies of a
walk for a list built once; it takes none.

### Why not recognize `range` or `==` by name?

Barb recognizes by shape. A program's own walk counting a number down
while building front to back fuses as `range` does, and its own
comparison of a list it builds is destructured as `equals` is.

## History

- **2026-12-07:** a walk swapping an element of a list goes straight to it,
  so the poller library keeps its sockets in a list.

- **2026-11-19:** a list a counting walk builds, read only by position
  and length, is never built. `walk-index` holds 32 KiB on x86-64 where
  it held 300, and runs 4.6 million instructions where it ran 14.7.

- **2026-11-17:** a range or a repeat read once by a fold, a `map` or a
  `filter` is never built, and neither is a list literal only compared.
  Queens, whose range is filtered and mapped through recursion, runs 27%
  fewer instructions on x86-64, 23% fewer cycles on the 6502, and is 16%
  smaller; a 1024 by 1024 interlaced PNG decoded through
  `List.range(width).fold` and `key == [grey]` takes 2.37 billion
  instructions rather than 3.75, within 6% of the decoder written as
  recursion and a match.
