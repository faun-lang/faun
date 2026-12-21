# Memory

This note owns how Faun's immutable values live in memory: reference
counting, where a count is taken and released, writing in place where
nothing else has a claim on a value, the copy made where something does,
and why no value can contain itself. All of it happens in the machine
tier, below anything a program can see. The tiers are described in
[architecture](architecture.md).

## What is counted

Machine IR stores each value in one of a few classes. Three of them carry a
reference count:

- **Cells:** a value of a recursive type, a sum of more than twelve leaves
  with its tag, or a product of more than thirty-two. A cell is immutable
  once built. Any narrower sum or product is held by value, as its leaves.
- **Sequence buffers,** which store a `List` or a `Str`: a buffer, where
  the sequence starts in it, and its length. A tail is the same buffer from
  one element on, so destructuring a list copies nothing. A declared type
  with a list's shape, an empty constructor and a step of one value and
  the rest, is stored the same way unless the program
  [uses it as a chain](#why-is-a-type-shaped-as-a-list-sometimes-a-chain-of-cells).
- **Naturals** too large to be immediate. A natural below half a word is
  stored in the word itself and counts nothing.

A buffer and a natural begin with two words: the bytes of its block, which
the heap reads to step from one block to the next, and its count. A cell
is its count and then its fields. Its tag is the low bits of its address,
which a cell starting on a word leaves clear
([why](#why-does-a-cell-keep-its-tag-in-its-address)), and its size is
known wherever it is built or given up, so it keeps none: cells of one
size lie in runs of their own ([why](#why-are-cells-kept-in-runs-of-one-size)).
A tree node of two links is three words. On the 6502, or in a program with
more tags than those bits hold, a cell keeps a block's two words, and its
tag beside its size or after its count
([how](#why-does-a-cell-share-its-sizes-word)).

A count that reaches the greatest a word holds stays there, as a static's
does: its object is never freed. Nothing a program can do is refused for
the size of a count.

Nothing else is counted: a word, a number known to fit a width, a type
whose constructors have no fields, and a one-constructor wrapper, which is
stored as what it wraps.

Data known before the program runs, such as a string literal, is laid out
in the image with a count that marks it static. It is never written or
freed. A constructor with no fields, in a sum whose other constructors have
fields, is one static cell, so building one allocates nothing.

A constant evaluated as the program runs is not static. The entry builds it
and passes it down as a parameter
([computation](../language/computation.md#a-constant-is-evaluated-once)), so it is
counted as any other value is.

## The layout plan

`crates/machine/src/ir/data_layout.rs` owns the layout choices. Lowering
chooses the value form when it demands a type. After target fitting and
claims placement, the plan uses surviving shapes to choose element
packing, cell headers, runs and region placement. Shape IDs are kept in
their existing order so the runtime routines and data keep theirs.

A list type carries a `ListForm`. The slice form supplies its leaves,
header and step. Lowering asks the form to assemble a list value or
describe a range of its elements. Buffer operations take those ranges.
Element access and the growth and release routine keys use the form. A cell form describes its allocation, with a separate
header layout for the tag. The switches in
`crates/machine/src/ir/data_layout/switches.rs` select the existing optional
decisions at compile time.

See [allocation census](census.md) for the lifetimes and sizes of the
physical blocks a compiled program acquires.

Run `faun report --target x86_64-linux FILE` to see value layouts,
surviving object shapes, call contracts and Barb variants. Add `--runtime`
for host routines, compiler helpers and individual machine fields.
Value sizes for
products and sums count their logical leaves. The object section gives
physical strides, offsets and headers. The compiler records the choices
during its normal passes, and the report prints them in stable order.

Add a form by defining its storage and operations, then giving the plan
the proof it needs to select the form and the reason to record when the
proof fails. Key any new runtime routines by the form they implement.
Test the selected form and a program where its proof fails. A form with
a variable stride needs its own element step and runtime routines for
operations that now use fixed-stride buffer copies.

The report traces stored lists through Barb, where field identities and
length bounds are still available. Each write, read and call connects
values with union-find. All callers of one formal parameter join, including
callers of Barb variants of the same function. The walk records facts
once and reads them for the completed families. Machine IR supplies
buffer element sizes and may-claim, index and growth evidence by buffer
type. A buffer type can cover several storage families, so that evidence
can rule out a form in more than one family.

The report shows which of five proposed stored forms the analysis can
qualify. It considers the two-word inline budget for Bounded and Fixed
and looks for one constant source for the slices of an outer list.
It shows the source expression where it can identify one, or the
function definition where later rewriting has obscured the expression.
The family analysis runs only for the report.

## Where counts are placed

Every retain and release is placed after the program's representation is
chosen:

- A claim is released right after the value's last use, not at the end of a
  scope.
- A use that keeps a value, such as a field of a new cell or an owned
  parameter, takes over the value's own claim where that use is the last.
  Nothing is retained only to be released.
- A parameter that its function neither keeps nor rebuilds is borrowed. The
  caller keeps its claim, and passing the value costs nothing.
- A value read from a field of a cell or a list the function holds is lent
  by it. While the function keeps its claim to the holder the value needs
  none, so testing a tag, a flag or a length through it counts nothing. A
  cell built from a value the function reads again takes the value's claim
  and lends it back the same way. A lent value is claimed only where it is
  read after the holder is given up or handed on: at the read where that
  is on the same path, and otherwise on entering the arm of the branch
  that keeps it. Claiming a cell's fields there and giving the cell up
  takes the cell apart, which counts nothing when nothing else holds it.
  A value whose last use keeps it is still claimed where it is read, and
  that use moves the claim.
- A loop that hands each round a cell read from the last one's fields, as
  a search down a tree does, borrows it the same way: the cell it started
  from holds every cell below it, so a step costs no count. So does a loop
  that goes on from an element of a list it borrows in another place, as
  an interpreter goes on from a function's body in the table of them. A
  target that counts claims by calls gives up a long chain of cells
  recursively, so there the walk owns them and gives each up as it leaves
  it.
- A value laid out before the program runs, such as the `Bottom` a
  `replace` leaves or the empty list a record starts with, holds the
  greatest count a word holds in data nothing writes. Where a target counts
  claims with inline code, a claim to one taken or given up reads that
  count and leaves it, without a call. Taking a claim adds one and tests
  the sum: it wraps to zero for such a value and is one for a freed block,
  which fails. Giving one up tests for the last claim first, which goes to
  the routine that frees the block, and then for this count. A target that
  counts claims by calls calls for each.
- A value laid out before the program runs, such as the empty buffer, counts
  no claims. A constructor of a tagged union fills the slots it does not use with such
  values. So a match that knows the tag, as `?` does on a `Result` a call
  returned, releases nothing for the other constructors' slots. A slot is
  known to hold one when every return reaching it does, under that tag.
- A value repeated onto an empty list, as `List.repeat` does, is one buffer
  and one fill where the element is one byte, or is zero. A natural that is
  zero is the zero word and counts no claims, so `List.repeat(0, n)` of
  naturals is filled too, with every slot counted as holding a claim from
  the start, as after that many pushes. Any other natural is pushed.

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
when it is built. So is a list literal with more elements than any list on
the target holds, 65,534 on the 6502, and the error points at the literal.

## Writing in place

A buffer whose count is one has no other claim on it, so its sequence may
be written where it lies:

- **Adding to the front** writes into room before the sequence.
- **Joining two sequences** writes the second into room after the first.
  Otherwise, on x86-64 and wasm32, it writes the first into room before the
  second.
- **Joining a sequence to a run of itself** writes the run after the
  sequence. This is how an LZ77 copy is written. It applies where the run
  is taken in the same function as the join.
- **Replacing an element** writes over it.
- **Otherwise** the sequence is copied first, to a new buffer with as much
  room again. So a run of additions costs a bounded number of copies per
  element. This is copy-on-write.

Four more rules make a count of one more common:

- **A pure read moves before an earlier write** of the same sequence,
  wherever everything the read needs is known there, so the write is in
  place.
- **An element read out and written back changed is emptied first.** The
  list gives up its claim on the element, so the element grows in place.
- **A buffer known to be unshared needs no count test.** This is known
  inside one function for a buffer that a walk rewrites at every step, and
  only for elements that contain no counts. A walk that builds a list as
  long as the one it reads, as `map` does, replaces each element where it
  lies. It counts the elements left, and machine IR reads the place it
  writes at from the count of rounds done, so the walk carries one counter
  and never tests that the place is inside the list. A walk whose buffer
  may be shared on entry copies it once there, and only where one of its
  writes relies on that: a walk that only reads its buffer, as reading a
  line from the unread input does, keeps the buffer it was passed.
- **A replaced element is written only where it changes.** A field read
  from the element it replaces, with nothing written to the list since, is
  already there, in place or in the copy a shared list gets. A word of only
  such fields is not written, and in a word of fields packed together the
  others are written over it, as `update` does to one field of a record.
  A counted field read so and read by nothing else keeps the claim the
  element held: none is taken where it is read, and in an unshared list
  none is given up where it is written. A shared list is copied, and the
  copy takes its own claim. This applies where counts are written inline
  and the element's other counted fields are few enough to give up there.
- **A cell is built in the block of a cell of the same size that was just
  given up,** as each node on the path down a tree is when a key is
  inserted. Only its changed fields are written. A parameter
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

### Why does a cell keep its tag in its address?

A block starts on a word, so the low bits of a cell's address are free:
three on a 64-bit word, two on 32, one on 16. Where every tag and variant
the program builds fits them, the address holds the tag, and a match
reads it from a register rather than from memory. A cell reused for
another case is written no tag. Its block's word 0 is its size alone, so
the allocator reads it as any block's.

Most families of cells build every cell with fields as one tag, as a tree
builds nodes beside one empty leaf. That tag, the one most families
share, is given a code of zero, so such a cell's address is its block's,
and its count is reached with nothing to clear. A cell with no fields is
laid out in the image followed by a word of ones, so its count reads as
all ones, a static's, wherever its address points. Where a branch has
tested a cell's tag, its fields are read at its address, less the code.

On x86-64 the tree probe ran 3.8% fewer instructions, and the probe whose
nodes choose their operation after building their operands took 40% less
memory: its nodes are built in a region, which kept the tag after the
count in every cell.

### Why does a cell share its size's word?

A cell's size is small and fixed by its shape, its tag is small, and so is
how far into the program's descriptors its own lies. Together they fit one
word, with bit 0 set to mark it, which no size sets since sizes are whole
words. A buffer, a natural and a free block keep the whole word for their
size, so nothing limits how large one may be. The heap's search tests the
mark on each block in use that it passes, and a freed cell's word is made
its size alone, so the rest of the heap reads sizes as before.

| Word    | Size bits | Tag bits                | Distance bits |
| ------- | --------- | ----------------------- | ------------- |
| 64 bits | 32        | 16                      | 16            |
| 64 bits | 16        | 16                      | 32            |
| 32 bits | 16        | 8                       | 8             |
| 32 bits | 8         | 8                       | 16            |
| 16 bits | 8         | as few as hold the tags | the rest      |

This is the layout where the tags do not fit a cell's address. The first
row that holds every cell the program builds is used for all of them,
since a tag is read before the shape is known. A program with a
cell, a tag or a table of descriptors too large for any row keeps the tag
and the distance in words of their own, as does one whose cells hold no
cell, which builds too few for the test in the search to pay, and one
with a region whose nodes keep a tag, which are laid out as a cell is
past its count.

On x86-64 the tree probe's peak memory fell 9.7% and wasm32's 11.3%; the
6502's binary-trees fell 17.6% for 3% more cycles and 118 bytes of image.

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

Once nothing reads the list between the read and the write, the compiler
first writes an empty element at that position and then writes the changed
one. Where the list is unshared, the first write is in place and releases
the list's claim on the element. Where the list is shared, the first write
copies it, as the one write would have, and nothing is lost.

The rewrite applies to an element that is a sequence or wraps one, changed
by appending, joining or replacing. An element built new, by adding to
the front of the old one, is not emptied. A map's buckets are written that
way with one or two entries each, and the second write cost more than the
copy of an entry that it saved.

### Why build a cell in the block of another?

Inserting a key into a tree gives up every node on the path down and builds
one of the same size for each. Reusing the block saves a free and an
allocation per node, and writes only what changed. 20,000 keys put into a
`SortedMap` and half removed ran 52% fewer instructions.

The cost is that a function must have the only claim on what it
destructures, so its parameter is owned where it would have been borrowed.
Only a target that counts claims with inline code reuses a block, so the
6502 does not.

### Why is a type shaped as a list sometimes a chain of cells?

A step added to a buffer is written in place only where nothing else has a
claim on the buffer. A program that extends a value it still uses has two
claims, so each step copies every element. A search that tries each move
from one position does this. nqueens extends each placement once for every
safe column, and for 13 queens it copied 4.67 million buffers.

So Barb makes such a type a chain before it recognizes anything of
sequences ([`chains.rs`](../../crates/barb/src/chains.rs)): each step is a
cell that references the next, and a step built on a shared value shares
it. nqueens for 13 queens ran 19% fewer instructions, and its peak memory
fell from about 320 MB to about 105 MB.

A type becomes a chain only where all of these are true:

- **It is extended while in use.** A step is built on a value that the same
  definition reads again afterwards, directly or through a call.
- **Nothing reads it as a list.** No recognized sequence operation takes or
  returns it. A length, a slice, a replaced element or an element added at
  the end costs a walk of a chain.
- **No external routine takes or returns it.**
- **No walk of it uses stack for every step.** A definition that calls
  itself outside tail position while it builds or walks a sequence is
  compiled to a loop. The same definition over a chain is not. So where a
  cycle of calls has such a call, it may neither return the type nor pass
  itself a different value of it.
- **The target releases a chain in constant stack.** The 6502 releases one
  with a call for each cell, so there the type stays a buffer.

The cost is that the last two rules decline programs a chain would suit. A
depth-first search that calls itself with one more step is as deep either
way, and it keeps the buffer, because nothing yet says which cycles later
passes compile to loops. A stack that is built by one such definition and
summed by another keeps the buffer too. The towers benchmark is one, and
runs 2.1 times as many instructions as it would with a chain.
`faun report` shows the layout chosen and why.

### Why is a join a routine and not inline code?

Choosing which side to write into takes more code than a call. A program
that joins often is smaller with one routine per element layout. A tiny
program that joins once is larger. The 6502 joins only after the first sequence: its calls
pass four values and return one, and the routine takes six and returns two.

### When is a chain of joins written in one buffer?

An interpolation such as `"${a} has ${n} bytes"` is a chain of joins. Written
in one buffer, its pieces are copied once into a buffer of their total
length, where each join of the chain would grow the text so far. The
pieces are passed in a frame to a routine that writes them.

The routine is one for the whole program, but a chain run once does too
little to pay for it beside the join routine: built in one buffer, chains
of four pieces made x86-64 binary-trees' image 7.6% larger and
fannkuch-redux's 4.9%, for no speed. So a chain of fewer than eight pieces
is written by joins, unless the program has the routine anyway, for a long
chain or because no other join is left. Then every chain is written by it:
`respond`'s row of seven pieces, beside a chain of nine, runs a fifth fewer
instructions. On wasm32 the frame is in linear memory and each chain pays
for its own, so there only a chain of eight or more is written so.

The first piece is left to the join where it might grow in place, as a
text carried round a loop does, appended to in place each time where
copying it would make the loop quadratic. A literal, a piece needed again
in the chain, or one borrowed from a holder that outlives it, such as a
field of an element of a list being walked, is copied either way, so its
chain is written in one buffer: `save-load`'s lines start with a player's
name, and run a fifth fewer instructions written so.

### Why not a standard-library `extend_from`?

Rust's `extend_from_within` appends a run of a vector to itself in place.
The [compression](compression.md) note proposed the same for Faun,
`List.extend_from(out, from, count)`. Once a run of a list joined to that
list is written in place, a `concat` of the list and a `drop` and `take` of
itself does the same with words a reader already knows, and every program
that joins a list to a part of itself gains.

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
arguments is an [open question](#open-questions).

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
of two no wider than a word, so no leaf needs padding before it. The one
leaf wider than a word, a 64-bit number on wasm32, is aligned as a word
is, so it needs none either and takes the bytes its two words did. In the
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

A branch answering such an element's fields, such as `get` answering the
element or a record of constants, answers the word they lie in, a constant
word where it answered constants. Each field is taken out of the word where
it is first read after the branch, within the arm of a later branch that
reads it there. So one register holds the record until each field is
needed, where twelve fields taken out at once were each kept in the frame.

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

### Why are cells kept in runs of one size?

A cell's size is fixed by its shape, and the code that builds it or gives
it up knows the shape, so a cell need not say its size. But the heap's
search steps from block to block by their sizes, so a cell without one
cannot lie among its blocks. Cells of one size therefore lie end to end in
runs, and each run is one block of the heap, which says how large its cells
are. A cell is taken from its size's list of free cells, or else from the
run being filled; a cell given up joins that list. Neither searches,
splits or rounds.

A sweep gives back every run whose cells are all free, before an owned
heap uses more and where a heap
[gives its lists back](#why-does-a-large-heap-grow-before-it-is-searched-whole),
so a program that builds and drops many cells of one size and then others
does not keep both. The address the program holds is a word before
a cell's count, where a block's size would be, so a cell's fields lie where
they did and a test reading the heap walks a run by its cells' size.

On x86-64 a tree node of two links fell from 32 bytes to 24, and on wasm32
from 16 to 12; `expression-problem` took 37% less memory and ran 19% fewer
instructions.

### Why keep freed small blocks in lists by size?

A search walks every live block between its start and the first free block
that is large enough. A program that frees and allocates as it runs, as a
server does for each request, requests the same few sizes again and again.
The search was a fifth of the time an HTTP server spent on each request.

So a freed block of one of 32 small sizes joins a list for its size, and
the next request of that size takes it. Before an owned heap would use
more, and before a heap of up to a mebibyte would grow, every list is
returned to the search, so there the lists never make the heap larger.
The 6502 has no lists, because they are code and its runtime favours size.

### Why does a large heap grow before it is searched whole?

A search that finds nothing has passed every live block, and returning the
lists to the search starts it again from the first arena. A program that
keeps many small blocks and requests ever larger ones, as a list growing
beside half a million live cells does, paid for both walks each time the
lists had gathered a little: conjugate-gradient passed 26 million live
blocks in 33 such walks, 37% of its cycles, and nqueens 22 million.

So a search ends its round at the end of the newest arena, and goes round
again only for what pays for the walk. The heap counts the bytes that have
gone back to it since a search last went round. Where they come to an
sixteenth of the heap beyond its first mebibyte, the search goes round once
more as the heap is. Otherwise, where the lists and the empty runs of
cells would make up the sixteenth, they are given back and the search goes
round once more. Otherwise the heap grows, and the lists and the runs keep
their blocks for the requests that take them without a search.

A heap of up to a mebibyte is searched whole as before, so a small program
uses no more memory. A larger one grows with less than a sixteenth of it
free and unseen. Conjugate-gradient runs 13% fewer instructions, graph 14%
and nqueens 3%; graph's peak memory rose 3% and conjugate-gradient's 2%,
the most of the benchmark programs. An eighth saved the same walks and
cost save-load 5% more memory; a thirty-second saved a little less.

## Open questions

- Whether a definition should be compiled once for each way its callers
  pass its arguments, as a generic one is compiled once per type: a version
  for unshared arguments writes them in place with no count test, and one
  for arguments the caller keeps borrows them. Two versions would cover a
  function that calls itself. The cost is code size and compile time, and a
  list read from a record's field would still be tested. A count test is a
  load, a comparison and a well-predicted branch, so first measure how many
  run in hot code, and first infer the facts that need no copies: a result
  new on every path, and a parameter every caller passes unshared.

## History

- **2026-12-20:** a heap over a mebibyte is searched whole only where what
  was freed pays for the walk. Before, every heap was searched whole, and
  again with its lists returned, before it grew.
- **2026-12-07:** the 6502's heap is owned. Before, it was requested, first
  1 KiB doubled each time and from 2026-11-18 grown by a quarter.
- **2026-11-18:** fields lie widest first. Before, they lay in the order
  the type named them, each padded to its width.

## Related

- [Architecture](architecture.md): the tiers, and where the machine tier
  stands among them
- [Barb](barb.md): the list work removed above this tier
- [Effects](../language/forms/effects.md): files, which are closed explicitly where
  memory is freed implicitly
- [Collections](../language/values/collections.md): `List`, `Str` and `Map`, the
  values stored in buffers
- [Pattern matching](../language/forms/pattern-matching.md): binding a name again,
  which lets the old value die
