# Memory

This note owns how Faun's immutable values live in memory: reference
counting, where a count is taken and released, writing in place where
nothing else has a claim on a value, the copy made where something does,
and why no value can contain itself. All of it happens in the machine tier
(`crates/core/src/ir`), below anything a program can see. The tiers are
described in [architecture](architecture.md).

## What is counted

Machine IR stores each value in one of a few classes. Three of them carry a
reference count:

- **Cells:** a sum with fields, or a product too wide to store flat. A cell
  is immutable once built.
- **Sequence buffers,** which store a `List` or a `Str`: a buffer, where
  the sequence starts in it, and its length. A tail is the same buffer from
  one element on, so destructuring a list copies nothing.
- **Naturals** too large to be immediate. A natural below half a word is
  stored in the word itself and counts nothing.

Nothing else is counted: a word, a number known to fit a width, a type
whose constructors have no fields, and a one-constructor wrapper, which is
stored as what it wraps.

Data known before the program runs, such as a string literal, is laid out
in the image with a count that marks it static. It is never written or
freed. A constructor with no fields, in a sum whose other constructors have
fields, is one static cell, so building one allocates nothing.

A constant evaluated as the program runs is not static. The entry builds it
and passes it down as a parameter
([computation](../computation.md#a-constant-is-worked-out-once)), so it is
counted as any other value is.

## Where counts are placed

Lowering places every retain and release after it has chosen the program's
representation:

- A claim is released right after the value's last use, not at the end of a
  scope.
- A use that keeps a value, such as a field of a new cell or an owned
  parameter, takes over the value's own claim where that use is the last.
  Nothing is retained only to be released.
- A parameter that its function neither keeps nor rebuilds is borrowed. The
  caller keeps its claim, and passing the value costs nothing.

When the last claim on an object is released, the claims of its fields are
released and its block returns to the heap. A release walks only the kinds
of claim that some object of the program has. A program whose lists contain
only numbers has no release that could call itself.

A target says where the heap's memory comes from:

- **Requested.** x86-64, macOS and wasm32 request more from the system as
  the heap fills.
- **Owned.** On the 6502 and the MKR WiFi 1010, nothing else uses the
  memory that the image leaves. The heap shares it with the stack, and the
  split is fixed when the program is laid out. A program without recursion
  gets exactly the stack its deepest calls need.

A program that runs out of memory exits with status 2. A program whose
calls go deeper than its stack exits with status 3, and writes `stack
overflow` to standard error where there is one. A program without recursion
whose calls could go that deep on the 6502 or the MKR WiFi 1010 is rejected
when it is built.

## Writing in place

A buffer whose count is one has no other claim on it, so its sequence may
be written where it lies:

- **Adding to the front** writes into room before the sequence.
- **Joining two sequences,** `a.concat(b)`, writes `b` into room after `a`.
  Otherwise, on x86-64 and wasm32, it writes `a` into room before `b`. So
  `[x].concat(built)` grows at its front as a sequence joined at its end
  grows there.
- **Joining a sequence to a run of itself,**
  `out.concat(out.drop(k).take(n))`, writes the run after `out`. This is how
  an LZ77 copy is written. It applies where the run is taken in the same
  function as the join.
- **Replacing an element** writes over it.
- **Otherwise** the sequence is copied first, to a new buffer with as much
  room again. So a run of additions costs a bounded number of copies per
  element. This is copy-on-write.

Four more rules make a count of one more common:

- **A pure read moves before an earlier write** of the same sequence,
  wherever everything the read needs is known there. In `{head:
  head.put(key, at), prev: prev.put(at, head.get(key).ok_or(0))}`, the
  `get` of `head` runs before its `put`, and the `put` writes in place.
- **An element read out and written back changed is emptied first.** In
  `buckets.put(at, buckets.get(at).ok_or([]).append(value))`, the list
  gives up its claim on the bucket, so the bucket grows in place.
- **A buffer known to be unshared needs no count test.** This is known
  inside one function for a buffer that a walk rewrites at every step, and
  only for elements that contain no counts. A walk that builds a list as
  long as the one it reads, as `map` does, replaces each element where it
  lies.
- **A cell is built in the block of a cell of the same size that was just
  given up,** as each node on the path down a tree is when a key is
  inserted. Only its tag and its changed fields are written. A parameter
  that is destructured and rebuilt is therefore owned, not borrowed.

A list that is only walked once, only read by position, or only compared is
never built at all ([Barb](barb.md#the-schedule)).

## Rationale

### Why reference counting and not a tracing collector?

A count of one says that nothing else can see a value, and that is what
allows an immutable list to be written in place. A tracing collector knows
nothing about a value between collections, so a language built on one
either copies or adds mutation to the source. In n-body, writing lists in
place, with the fusions that it allowed and the buffers known statically to
be unshared, took a step from 866 cycles to 309.

Counting also needs no collector: no pauses, no search for roots in every
frame, and memory returned right after its last use. The same few routines,
written in machine IR, serve x86-64, wasm32 and a 6502 with a 16-bit
address space.

The cost is the counting itself. A baseline profile of n-body spent 8% of
its time releasing cells and buffers and 36% allocating, for lists that a C
program keeps in one array. The recourses are the ones above: borrowed
parameters, claims moved and not copied, and uniqueness known before the
program runs.

### Why does the compiler move reads before writes, and not the program?

The order in which a program reads and writes a list is fixed by how it is
written: a record's fields left to right, an argument before its call.
Whether a write is in place depends on that order, and nothing in the
source says so. A hash chain's insert reads the old head in its second
field after its first field writes the new one, and it copied all 1024
heads for every byte. A run of `out` joined to `out` had two claims on the
buffer and copied the whole window for every match, which made inflate
quadratic: 8.2 billion instructions for 300 KB, and 49 million once the
join was in place. Both programs are written as the algorithm reads, and a
programmer who does not know the rule can find it only with a profile.

Moving a pure computation earlier preserves meaning. It reads only values,
and Barb already moves pure work to either side of an effect. So the
compiler, which knows where a write is and what reads the written value
afterwards, puts the reads first.

The cost is a rule with an edge. Only a read whose inputs are all known
before the write moves. It moves only before a write that Barb recognizes
as replacing, adding or joining. A run joined to its list is written in
place only where the run is taken in the same function as the join. The
recourse elsewhere is to bind the read first.

### Why empty an element before it is written back?

An element read out of a list and changed has two claims when it is
changed: the name it was read into, and the list, which is written only
afterwards. So a radix sort that appends a value to its bucket copied the
whole bucket for every value. Dealing 80,000 values into 16 buckets took
9.85 billion instructions, and takes 48 million.

Barb rewrites `put(xs, i, e)` as `put(put(xs, i, []), i, e)` once nothing
reads the list between the read and the write. Where `xs` is unshared, the
first `put` writes in place and releases the list's claim on the element.
Where `xs` is shared, the first `put` copies it, as the one `put` would
have, and nothing is lost.

The rewrite applies to an element that is a sequence or wraps one, changed
by appending, joining or replacing. An element built new, as `[x, *bucket]`
builds one, is not emptied. A map's buckets are written that way with one
or two entries each, and the second `put` cost more than the copy of an
entry that it saved.

### Why build a cell in the block of another?

Inserting a key into a tree gives up every node on the path down and builds
one of the same size for each. Reusing the block saves a free and an
allocation per node, and writes only what changed. 20,000 keys put into a
`SortedMap` and half removed ran 52% fewer instructions.

The cost is that a function must have the only claim on what it
destructures, so its parameter is owned where it would have been borrowed.
Only a target that counts claims with inline code reuses a block, so the
6502 and `faun build --small` do not.

### Why is a join a routine and not inline code?

Choosing which side to write into takes more code than a call. A program
that joins often is smaller with one routine per element layout. A tiny
program that joins once is larger, and `faun build --small` leaves the
choice out there. The 6502 joins only after the first sequence: its calls
pass four values and return one, and the routine takes six and returns two.

### Why not a standard-library `extend_from`?

Rust's `extend_from_within` appends a run of a vector to itself in place.
The [compression](../compression.md) note proposed the same for Faun,
`List.extend_from(out, from, count)`. Once a run of a list joined to that
list is written in place, `out.concat(out.drop(from).take(count))` does the
same with words a reader already knows, and every program that joins a list
to a part of itself gains.

An LZ77 copy whose distance is shorter than its length repeats what it
writes. Neither `concat` nor `extend_from_within` does that, so a decoder
still copies that case one byte at a time.

### Why can no value contain itself?

A cycle needs a value that points back at one built after it, and Faun has
no way to build one. Values are immutable, so nothing is changed to point
elsewhere once built. Evaluation is strict, so every field exists before
the value that contains it. There are no references, and functions are not
values, so no closure can capture the value it lives in.

So reference counting frees everything a program drops, with no cycle
collector beside it. The cost is that a structure with a back edge, such as
a doubly linked list or a graph whose nodes point at each other, is stored
as data that names its parts. A node's neighbours are indices or keys in a
`Map`, as in the graph library.

### Why no borrow or lifetime syntax?

A value cannot change, so any number of names may share it, and a count
decides when it is freed. Nothing that a borrow protects against can
happen: there is no write through one name that another sees. Whether a
parameter is borrowed or owned is a fact the compiler infers, for speed
alone. It infers one fact per parameter of a definition, whatever the
callers have. Compiling a definition once for each way its callers pass its
arguments is weighed in
[specializing by ownership](../ownership-specialization.md).

The cost is that a program's speed depends on facts it does not write:
whether a buffer is shared, whether a parameter is borrowed. A program
cannot ask for an error where an update it expected in place copies. The
recourse is `faun emit target`, which prints the program with every count
placed.

### Why is writing in place invisible to a program?

Values have no identity. There is no pointer equality, no address and no
reference in the language, and Barb forbids them below it. A buffer is
written in place only where nothing else has a claim on it, so no other
name can see it change. Anywhere else it is copied first. Either way, every
name keeps the value it was bound to: `snapshot = order` stays what it was
when `order` is bound again.

The cost is that the difference shows only in time. Keeping an old value
alive, as `snapshot` does, makes the next update of `order` a copy of the
whole list. The recourse is to let a name die before its value is updated,
which binding the name again does.

### Why do fields lie widest first?

A cell's fields and a sequence's elements are ordered by width: a word
before a four-byte number, then two bytes, then one. Every leaf is a power
of two no wider than a word, so no leaf needs padding before it. In the
order the type names them, a byte before a word took eight bytes.

Leaves of one width keep the order of the type: a record's fields by name,
a constructor's by position. So a layout depends on the type alone, and not
on the order in which the compiler met the fields. What the runtime or the
system fixes, such as a header or the arguments a system passes a program,
is never reordered.

### Why pack an element's small numbers by their bits?

Where it takes fewer bytes, an element of a sequence built at run time
packs its small numbers into shared bytes. A deflate block's symbols,
`[Literal(U8), Match(Nat, Nat)]`, lie four bytes apart and not six. A
cell, and a table laid out in the image, are not packed.

### Why does an allocation search from the last one?

Both kinds of heap search for a free block starting from the last
allocation, and join the free blocks they pass. Starting every search from
the bottom made binary-trees four times slower, because the search passes
every live block.

An owned heap searches only the part it has used, and uses a quarter more
when that part has no room. Using all the memory from the start spread a
small program's blocks over all of it.

### Why does the 6502 own its heap?

On the 6502 nothing else uses the memory, so the target knows the heap's
start and size once the program is laid out. The runtime then needs no
routine to request memory, and no frame is measured against the heap as
the program runs. With that, and releases that walk only what a program
has, the brick breaker cartridge went from 9,483 bytes to 6,597.

### Why keep freed small blocks in lists by size?

A search walks every live block between its start and the first free block
that is large enough. A program that frees and allocates as it runs, as a
server does for each request, requests the same few sizes again and again.
The search was a fifth of the time an HTTP server spent on each request.

So a freed block of one of 32 small sizes joins a list for its size, and
the next request of that size takes it. Before the heap would grow, every
list is returned to the search, so the lists never make the heap larger.
The 6502 has no lists, because they are code and its runtime favours size.

## Open questions

- Whether a definition should be compiled once for each way its callers
  pass its arguments, and whether a result is known to be new. Today no
  parameter and no result of a call is known to be unshared, so a write
  after one needs a count test. The design, its costs and how to measure it
  first are in [specializing by ownership](../ownership-specialization.md).

## History

- **2026-12-07:** the 6502's heap is owned. Before, it was requested, first
  1 KiB doubled each time and from 2026-11-18 grown by a quarter.
- **2026-11-18:** fields lie widest first. Before, they lay in the order
  the type named them, each padded to its width.

## Related

- [Architecture](architecture.md): the tiers, and where the machine tier
  stands among them
- [Barb](barb.md): the list work removed above this tier
- [Effects](../forms/effects.md): files, which are closed explicitly where
  memory is freed implicitly
- [Collections](../values/collections.md): `List`, `Str` and `Map`, the
  values stored in buffers
- [Pattern matching](../forms/pattern-matching.md): binding a name again,
  which lets the old value die
