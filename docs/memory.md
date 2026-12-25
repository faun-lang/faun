# Memory

How immutable values live in memory. All of it happens in machine IR, and a
program cannot observe any of it but by time and space. [`faun emit storage`](#seeing-what-a-program-does)
and `faun emit claims` show the choices.

## What is counted

A value is stored as a machine word, as its fields side by side, or as one
of three objects with a reference count:

- **A cell:** a value of a recursive type, or one too wide to pass by value,
  with more than 12 fields with a tag or 32 without.
- **A sequence buffer:** a `List` or a `Str` is a buffer, a start and a
  length. A tail, `drop` or `keep` is the same buffer with another start or
  length, so it copies nothing. A declared type shaped as a list is stored
  so too, unless the program extends values of it that it still uses, as a
  search does. Then it is a chain of cells, whose steps share their rest.
- **A large natural.** A small one is in the word itself.

A one-constructor wrapper is stored as what it wraps. Data known at compile
time, and a constructor without fields, lie in the image with a count that
is never changed. A constant computed at run time is built by the entry and
passed down, so it is counted like any value.

Layout details worth knowing:

- **Fields lie widest first,** so nothing needs padding. A list element's
  small numbers are packed by their bits.
- **A cell's tag is in the low bits of its address** where the program's
  tags fit, so a match reads no memory.
- **Cells of one size lie in runs,** so a cell stores no size. A tree node
  of two links is 24 bytes on x86-64: a count and two links.

## Where counts are placed

- **A claim is released after the last use,** not at the end of a scope.
- **A use that keeps a value takes over its last claim,** so nothing is
  counted up only to be counted down.
- **A parameter that is only read is borrowed,** and costs no count. This
  is inferred, one fact for each parameter.
- **A field read from a value the function holds is lent by it,** and is
  claimed only where it outlives the holder.

- **An empty rest lets go of its buffer where it is stored** in a cell or a
  list, so a program that keeps what is left of each input keeps no input. Only
  a list that can be an empty rest is tested. One that only a local holds keeps
  the buffer until its last use, and a rest with any element keeps all of it.

A release walks only the kinds of field the program has.

## Writing in place

A count of one means nothing else can see the value, so it may be written
where it lies. Anything shared is copied first.

- An append, a join, a prepend or a `set` on an unshared list writes into
  its buffer. A list that outgrows the buffer moves to one with room to
  spare for as many elements as it had, and one written once has none.
- `out.concat(out.slice(i, n))` appends a run of a list to itself in
  place, where the run is taken in the same function.
- A rebuilt cell reuses the block of a cell of its size just given up, as
  each node on the path of a tree insert does. A shared one that keeps half
  its fields or more is copied whole by a routine every such place calls.

The compiler makes a count of one more common: it moves a pure read before
the write that would invalidate it, and empties an element of a list while
it is changed, so the element is unshared too. Where a buffer is known to be
unshared, the test is left out. That is followed through calls: a parameter is
unshared where every caller passes a list it does not use again.

A program keeps this by letting an old value die: bind the name again,
`order = order.append(x)`. A `snapshot = order` that is read later makes the
next write a copy.

## The heap

The allocator is written in machine IR. A freed small block joins a list for
its size. What follows depends on where the memory comes from.

A heap that grows finds a free block without passing blocks in use, whose
headers are mostly not in the cache:

- A larger freed block is joined to the free blocks after it and put in a bin,
  with others of up to twice its size.
- A new block is split from one free block, the front, where no list or bin
  has room. So blocks made in turn lie end to end.
- Where nothing has room, a sweep of the whole heap joins every free block to
  its neighbours. It passes every block, so in a heap over 1 MiB it waits until
  a sixteenth of the heap was freed. Until then the heap grows.

A heap that cannot grow is searched on from the last allocation, which takes
less code.

A target provides memory in one of two ways:

- **Requested** from the system as the heap fills: x86-64, macOS, wasm32.
- **Owned:** on the 6502 and the board, the heap and the stack share what
  the image leaves, and the split is fixed when the program is laid out.

The optional routines are `map`, `unmap`, `remap`, `huge_pages` and
`set_heap_end`. Fresh
bytes are zero, and a routine that fails returns an address too near the top
of memory to use. A target without a routine omits it, and the runtime does
without.

On x86-64 Linux a block of 128 KiB or more is a mapping of its own, which
grows by moving pages. In the heap, a doubling buffer leaves holes too small to
reuse: reading 100 MiB held 298 MiB, and holds 103 MiB.

The runtime asks Linux for huge pages, of 2 MiB, which save most of the page
faults a large list costs. Where free memory is in small pieces, Linux stops
the program at each one to look for room, which costs far more than it saves.
So the runtime looks at the first huge page of each new mapping, and stops
asking for good the first time it is not given one.

The pages of large blocks released are kept for the next ones, in up to four
runs. A block takes the run of its own size, or else the front of the
longest, and grows over the rest. So a loop that builds a few pictures each
round, and drops those of the round before, makes no system call for memory.
What is kept is at most what blocks have used at once, less what they use now,
so keeping pages maps no more than the program once needed. The heap unmaps
what is kept before it grows.

A program that runs out of memory exits with status 2, and one that runs out
of stack with status 3. On WASI the engine ends one that is out of stack.

## Seeing what a program does

`faun emit storage f.fn` lists each function and type of a package with its
tags, and under a function its parameters, its result and the expressions
that use storage. `--only List.map` shows one definition, which may be a
library's.

A function and an expression each have one tag for what they do with storage,
the costliest of those that apply, and the table starts with these from the
cheapest. A function's counts all that it calls. An expression's counts the
library functions it calls, but a call of the package's own has no line, since
that function has one of its own.

The compiler makes copies of a function, inlines some, and joins loops. A
storage tag is that of the costliest copy, and a parameter's or a result's is
printed only where it is true of every copy. A line `(on entry)` is what a
function that repeats itself does once, before it starts. A library without a
`main!` is shown as its expectations use it, and most of them are worked out
in advance.

| Tag | Meaning |
| --- | --- |
| `no allocation` | It takes no storage from the heap, apart from numbers too large for a word. |
| `in place` | It writes to storage that nothing else holds. |
| `in place if unshared` | It writes to storage it was given, or to a copy if something else holds that. |
| `allocates` | It takes new storage from the heap when it runs. |
| `copies` | It copies elements of a list to a new one, whoever holds the old one. |
| `allocation unknown` | Something near it uses storage, and may be part of it. |
| `may grow` | Its list moves to a larger buffer when out of room. |
| `calls host` | It calls the host, which may use memory of its own. |
| `inlined` | It has no function of its own: its body is in its callers. |
| `no code` | No code is known to be left of it: unused, or worked out in advance. |
| `by value` | It is held directly, with no storage of its own. |
| `borrowed` | It is only read: the caller keeps it, and nothing is counted. |
| `owned` | It is taken over: a caller that still needs it shares it. |
| `not passed` | No copy takes it: it is a function, constant, empty or never read. |
| `unknown` | The compiled copies pass it in different ways. |
| `unshared` | Nothing else holds the list, in any call the program makes. |
| `shares NAME` | It is part of that parameter's list, not a copy. |
| `cell` | Each value is in a cell of its own, held by reference. |
| `shared buffer` | Elements are in a buffer that several lists can share. |
| `N bytes` | One value takes this many: for a cell, the largest with its header; for a list, not its elements. |

## Why

- **Why reference counts, not a tracing collector?** A count of one is what
  allows an immutable value to be written in place. It also needs no pauses,
  no search for roots, and little code on a 6502. The cost is the counting,
  which borrowing and moving claims mostly remove.
- **Why can no value contain itself?** Nothing is changed after it is built,
  every field exists before its value, and functions are not values. So
  counting frees everything. The cost is that a graph names its nodes by
  index or key.
- **Why no borrow syntax?** Nothing a borrow protects against can happen: no
  write through one name is seen through another. The cost is that a program
  cannot ask for an error where an update copies.
- **Why does the compiler reorder reads and writes?** Whether a write is in
  place depends on an order nothing in the source shows. A hash chain that
  read the old head after writing the new one copied 1,024 heads for every
  byte.

## Open questions

- Compiling a definition once for each way its callers share its arguments,
  as it is compiled once per type.
- Regions of address space reserved and committed as they fill, for Windows
  and macOS, in place of `remap`.
