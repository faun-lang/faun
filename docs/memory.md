# Memory

This note describes how immutable values are stored in memory. The decisions
are made in machine IR, and a program can only notice them through its running
time and the memory it uses. [`faun emit storage`](#seeing-what-a-program-does)
and `faun emit claims` show them.

## What is counted

A value is stored as a machine word, as its fields side by side, or as one
of three objects with a reference count:

- **A cell** holds a value of a recursive type, or a value that is too wide to
  pass as its separate fields. The limit is 12 fields, counting the tag, for a
  type with several constructors, and 32 for a type with one.
- **A sequence buffer** holds the elements of a `List` or a `Str`. The list
  itself is a buffer, a start and a length. A tail, `drop` or `keep` uses the
  same buffer with another start or length, so it copies nothing. A type you
  declare with the shape of a list is usually stored this way too. If the
  program extends values of the type that it still uses, as a search does when
  it tries several moves from one position, a buffer would be copied each
  time. The type can then become a chain of cells, which share the rest of the
  chain, as long as no list operation reads it.
- **A large natural** has an object of its own. A small one is stored in the
  word itself.

A type with one constructor and one field is stored as that field. Data known
at compile time, and constructors without fields, are stored in the image with
a count that never changes. If a constant is computed at run time, the entry
builds it and passes it down, so it is counted like any other value.

The layout saves space in these ways:

- Fields are ordered from widest to narrowest, so they need no padding between
  them. The small numbers in a list element are packed by their bits.
- A cell's tag is stored in the low bits of its address if the program's tags
  fit there. A match can then test the tag without reading memory.
- When the tags are in the addresses, targets with words of 32 bits or more
  keep cells of the same size together in runs, so a cell doesn't store its
  size. A tree node with two links then takes 24 bytes on x86-64: a count and
  the two links.

## Where counts are placed

A claim is one counted reference to an object. The compiler places claims as
follows:

- A claim is released right after the last use of the value, which can be well
  before the end of the scope.
- If the last use of a value stores it or passes it on, that use takes over
  the claim, so the count doesn't have to go up and then down again.
- A parameter that is only read is borrowed, and costs no counting. The
  compiler infers this once for each parameter.
- A field read from a value that the function holds is borrowed from that
  value. It gets a claim of its own only where it outlives the value.
- An empty rest of a list gives up its buffer when it is stored in a cell or
  another list. So a program can keep what is left of each input without keeping
  the input. The compiler adds the test only for lists that can be an empty rest.
  A rest in a local keeps the buffer until its last use, and a rest with any
  element keeps all of it.

The code that releases an object only handles the kinds of field that the
program has.

## Writing in place

If an object's count is one, no other part of the program can see it, so it can
be overwritten. A shared object is copied first.

- An append, a join, a prepend or a `set` on an unshared list writes into its
  buffer. When a list runs out of room, it moves to a new buffer with spare
  space for as many elements as it already had. Lists that are only written
  once don't get spare space.
- `out.concat(out.slice(i, n))` appends part of a list to the same list in
  place, if the slice is taken in the same function.
- When a program takes a cell apart and builds another of the same size, the
  new cell reuses the old one's memory. A tree insert does this at each node on
  its path. If the old cell is shared and the new one keeps at least half its
  fields, the cell is copied whole by a routine that all such places call. The
  6502 does neither, because it has too little room for the code.

The compiler also arranges the code so that more counts are one. It moves a
pure read before a write that would invalidate it. While an element of a list
is being changed, it takes the element out of the list, so that the element is
unshared too. If a buffer is known to be unshared, the test of its count is
left out. The compiler follows this through calls: a parameter is unshared if
every caller passes an unshared list that it doesn't use again.

To keep updates in place in your own program, stop using the old value. The
usual way is to bind the same name again, as in `order = order.append(x)`. If
you write `snapshot = order` and read `snapshot` later, the next write to
`order` makes a copy.

## The heap

The allocator is written in machine IR. When a small block is freed, it joins a
list of free blocks of its size. On the 6502 there are no such lists. The rest
depends on where the target's memory comes from.

A heap that grows can find a free block without walking past the blocks in use,
whose headers are mostly not in the cache:

- When a larger block is freed, it is joined to the free blocks directly after
  it and put in a bin. Each bin holds the sizes between a power of two and the
  next.
- If the list or the bins have no room for a request, the new block is split
  from one free block, called the front. Blocks allocated in turn are therefore
  next to each other in memory.
- If the front has no room either, the whole heap is swept, which joins every
  free block to its neighbours. A sweep passes every block. So once the heap is
  over 1 MiB, it is swept only if enough was freed since the last sweep: a
  sixteenth of the part above 1 MiB. Otherwise it grows.

A heap that can't grow is searched from the last allocation onwards, which
takes less code.

A target provides memory in one of two ways:

- **Requested:** x86-64, macOS and wasm32 ask the system for more memory as the
  heap fills.
- **Owned:** on the 6502 and the board, the heap and the stack share the memory
  that the image leaves free. The split is fixed when the program is laid out.

A target can also provide the routines `map`, `unmap`, `remap`, `huge_pages`
and `set_heap_end`, and the runtime works without the ones it omits. The memory
that they add must be zero. If `map` or `remap` fails, it returns an address
too close to the top of memory to be used.

On x86-64 Linux, a block of 128 KiB or more gets a mapping of its own, which
grows by moving pages. Inside the heap, a buffer that keeps doubling leaves
holes that are too small to reuse. When these blocks were in the heap, reading
100 MiB held 298 MiB, and it now holds 103 MiB.

The runtime asks Linux for huge pages of 2 MiB, which avoid most of the page
faults of a large list. If free memory is in small pieces, though, Linux pauses
the program at each huge page to look for room, and that costs far more than
the huge pages save. So the runtime checks the first huge page of each new
mapping. If it isn't given one, it stops asking for good.

When large blocks are released, their pages are kept for the next ones, in up
to four runs. A new block takes the run of its own size if there is one.
Otherwise it takes the front of the longest run and can grow into the rest. A
loop that builds a few pictures in each round, and drops the ones from the
round before, therefore makes no system calls for memory. The pages kept and
the blocks in use together never exceed the most that blocks have used at once.
The heap unmaps the kept pages before it grows.

A program that runs out of memory exits with status 2, and one that runs out
of stack exits with status 3. On WASI, the engine ends a program that runs out
of stack.

## Seeing what a program does

`faun emit storage f.fn` lists each function and type of a package with its
tags. Under each function it lists the parameters, the result and the
expressions that use storage. `--only List.map` shows one definition, which can
be from a library.

The first five tags in the table say what a function or an expression does with
storage, from the cheapest to the costliest. Only the costliest one that
applies is shown. For a function, that includes everything it calls. For an
expression, it includes the library functions it calls. A call to a function of
the package has no line, because that function has its own entry. If the
compiler can't tell what a function does with storage, the function has the
tag `allocation unknown` instead.

The compiler can make several copies of a function, inline some of them and
join loops. A function's storage tag is the one of its costliest copy. A tag of
a parameter or a result is only printed if it is true of every copy. In a
function that calls itself, a line `(on entry)` shows what it does once, before
it starts repeating. A library without a `main!` is shown as its expectations
use it, and most of those are evaluated at compile time.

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

- **Why reference counts, not a tracing collector?** The compiler can write an
  immutable value in place when its count is one. Reference counts also need no
  pauses, no search for roots, and little code on a 6502. The cost is the
  counting itself, and most of that is removed by borrowing and by moving
  claims.
- **Why can no value contain itself?** A value can't change after it is built,
  all its fields exist before it does, and functions are not values. Counting
  therefore frees everything. The downside is that a graph has to refer to its
  nodes by index or key.
- **Why no borrow syntax?** Borrow checking is mainly for languages where one
  reference can change data that another is reading. Faun values are immutable,
  so it isn't needed. The downside is that you can't ask for a compile error
  when an update has to copy.
- **Why does the compiler reorder reads and writes?** Whether a write happens
  in place can depend on the order of reads and writes, and you can't see that
  in the source. For example, a hash chain that read the old head after writing
  the new one copied 1,024 heads for every byte.

## Open questions

- Compiling a definition once for each way that its callers share its
  arguments, in the same way that it is compiled once for each type.
- Reserving regions of address space on Windows and macOS and committing them
  as they fill, in place of `remap`.
