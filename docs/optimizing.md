# Optimizing

How to choose an optimization, and what earlier attempts taught.

## Choosing one

Start with a hot loop and ask what a good hand-written version would leave
out. Prefer removing a traversal, a copy or a large live buffer to tuning
instruction placement.

```sh
faun census --code -o code.json "$p" 1000000      # operations executed, by function
faun census -o heap.json "$p" 1000000             # allocations and lifetimes
faun emit barb "$p"                               # repeated traversals
faun emit machine "$p"                            # copies and checks in loops
```

Put the rule at the [earliest tier](architecture.md#where-a-pass-belongs)
that has the facts, reusing an existing analysis if there is one, and check
that the work is gone at the next tier. Test a program that must stay as it
was as well as one that improves.

The [probes](../src/cli/tests/probes) named `family-spelling`, such as
`count-fold` and `count-filter`, write one computation several ways. A natural
spelling that loses an optimization is the compiler's to fix.

None of these is an improvement: recognizing a program here by its name, text
or input; an answer computed in advance for the sizes measured; a check, an
error or a release of memory dropped; or a program changed to flatter a change.

## Measuring one

- **Which images changed:** build the probes and
  [workloads](../src/cli/tests/workloads) with the compilers before and after,
  for each target, and compare the files.
- **How they run:** `just bench faun` in
  [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks) counts time,
  instructions, memory, size and compile time on x86-64 Linux. Its README says
  how to give it this checkout.
- **What got much worse:** `faun-fuzz run --incumbent OLD/faun` compares fuel
  and memory on [random programs](../src/fuzz/README.md), on wasm32.

Instructions are not seconds. A `rep movs` or a `memory.copy` counts as one
however long the copy, and fewer instructions can form a longer dependency
chain.

## What helped

- **A change in Barb or machine IR reaches every target.** Comparing naturals
  as words, and folding a known shift, conversion, comparison and branch, each
  helped on three.
- **On x86-64 the waste is moves and spills, not reference counts.** They were
  a fifth of inflate's instructions. Five registers survive a call, so a loop
  that holds more across a call on a cold path spills, and the spill can land
  on the hot path.
- **Load at a loop's head what it reads only where the loop counts.** A hash
  probe runs about one round per entry, so loading at every loop's head made
  the tally probes slower.
- **Store a spilled value once, at its definition, where every path spills.**
  It runs as often as a store beside each call, and is less code.
- **Split counted walks.** Without it, probes burn up to ten times the fuel on
  wasm32.
- **Recognize a count of bits on every target.** Recognized only where a
  target has the instruction, Barb inlined the body elsewhere, and calling it
  ran 2.4 to 4.3 times as long.
- **Return a constant from `a & b` where `a` is false,** so the selector can
  thread the edge. It changes the software floats' shape, so run `just bless`
  after, or the float programs run a thousand times longer.
- **Ask for a leaf where a walk calls itself.** It saves a call for each leaf
  of a tree, but only where one path makes two of the calls or a loop makes
  them. A walk that returns the type it takes apart must keep its calls, or a
  sorted map copies each node it updates.
- **Do once what both arms of an unpredictable branch do,** choosing what they
  read first. union-find, merge-sort and sort-shapes took 18% to 20% less
  time, though their merges run 26% to 41% more instructions. Where the branch
  is predictable the choice costs time instead: sorting nearly ordered numbers
  took twice as long, and nearly ordered records 57% longer, since each round
  then waits for the last one's comparison.
- **Look at the rare path when a hot function counts references.** A function
  owns a list that any of its paths consumes, so every call claims and releases
  it. A `fold_right` that copied the list, run 21 times in 166,526 calls, cost
  zstd's decoder 13% of its instructions.
- **Take the digits of a long natural a word at a time.** Printing one divided
  it once per digit, and reading one multiplied it once per digit. The library
  writes both as a plain loop. Machine IR gathers up to 18 digits in a word,
  which makes a number of thousands of digits about 20 times faster to print or
  read. Keep the loop's body single: written once for words and once for long
  naturals, it cost 2.5% more compiling.

## Rejected, and what each would need

Add an entry when an idea fails: what it cost, and what would have to change
before trying again.

### Instructions and registers

- **A small constant as a move instead of `push`/`pop`.** 0.9% to 1.4% fewer
  instructions, no fewer cycles, and larger images. Tried three ways.
- **Testing a natural's tag in place instead of copying first.** 1.8% more
  instructions on inflate. The copy is the allocator moving the value off the
  next edge.
- **A peephole joining a copy and the sum after it.** It never matched: only
  allocation can put a sum's result in another register.
- **Merging branches on one condition by computing everything each
  returned.** 6% slower on the tally probes. Compute only what is read after
  the run.
- **Spilling at a loop's head everything the loop never reads.** 2.9% fewer
  instructions on inflate, but the sort probes ran 8% slower: an inner loop's
  head wrote its outer loop's values every round.
- **Loading at every loop's head what every path through it reads.** The tally
  probes ran 1% to 2.6% more. What decides is how many rounds the loop runs.
- **Moving a displaced value to a register only calls overwrite.** 40 programs
  ran up to 4% more, where calls are rare or beside a call anyway.
- **Allocating registers twice to learn what a back edge brings back.** Up to
  42% more compiling. It needs allocation per function.
- **Giving up a claim to a natural by a call.** Images 11% to 14% smaller, but
  `count-u64` ran 13.9% more when its counter landed in another register. It
  needs layout and allocation that do not read the code around a loop.
- **Testing for a value laid out before the program runs behind the count's
  own test.** Fewer operations, but 2% to 4% more instructions on x86-64, from
  moves on the path every claim takes. Testing for the last claim first
  worked. Choose the shape of code this common by measuring it.
- **Reversed-copy loops for scalar runs on wasm32.** Modules up to 4.3% larger
  for a few percent of fuel. They are on 64-bit targets only.
- **Writing a round that can only be the last without a loop.** richards ran
  1.6% more instructions, and nothing else moved.
- **Choosing without a branch what a later branch tests,** where the branch is
  on a loaded number. edit-distance ran 2.7% fewer instructions, but cd 5.9%
  and dijkstra 4.9% more, since both arms then run. It needs a measure of how
  often such branches are mispredicted. A distance between two loaded numbers
  is chosen all the same: it does not say which was the greater, so nothing
  follows from it.
- **Keeping the branch where what it chooses is part of an address.**
  camera-pipe ran 0.7% fewer instructions but took 2.8% longer.
- **Keeping the branch that asks whether a value is in the block it was in,**
  as a branch predictor foresees it. Only richards changed, and not its time.
- **Negating a small integer in one signed word,** as sums of integers are
  worked out. The test that both ways need costs as much as the one branch a
  negation has. Only a run of branches that asks three signs or orders, or two
  after rounding a float, is done in words.
- **Subtracting down to zero without a branch on x86-64,** by a conditional
  move from a zero in memory. The misses moved to the next test of the same
  sign.
- **Carrying the quotient of a carried quotient,** for `i / a % b` where `i`
  counts. The carries took 1.7% more instructions on bilateral-grid than the
  division they save. It needs timing, as a division is many cycles.
- **Calling a guarded definition only for its large arm,** the small arm
  written at the call. No benchmark's instructions changed.
- **Proving that arms agree by a table of every value of the bits they
  test.** The bits it then combined cost more than the branches did: jacobi-2d
  went from 1.3 times C's instructions to 13.6 times.

### Inlining, copies and constants

- **Inlining past the caller's allowance for cheap definitions.** 10% off
  inflate, nothing elsewhere, and 6502 images up to 1% larger.
- **Lifting every closed call into a constant.** mandelbrot's image grew 50%
  and its compile 30%. Lift only a chain that returns a structure.
- **Folding numerals before inlining.** mandelbrot ran 17% fewer instructions,
  but `F64.of_nat` was inlined whole: image 50% larger, compile 30% more. It
  needs inlining of only a helper's cheap guarded clause.
- **Copying every helper passed a closed argument.** Up to 35% more compiling
  for nothing. Copy only where reading the helper once shows a lift.
- **Following any field-less known value, such as `[]`, as a construction.**
  It copied walks for nothing and unrolled md5's digest four times. Follow
  only a construction built in a body run more than once.
- **Specializing a large definition to fold one known bit.** Two 18.5 KB copies
  of the deflater's `block` differed in two constants. A copy is kept only
  where it is at most 256 in size, or costs at most three quarters of its
  original. A limit of 64 raised fasta's 6502 memory 19%.
- **Answering a recognized append directly in constant evaluation.** 9% more
  compiling. Folding a list built at its end is quadratic, so `List.repeat`
  stays built from the end.

### Ranges and lists

- **Range analysis inside the Barb schedule.** Up to 174% more compiling, and
  no program faster by more than half a percent.
- **Rewriting a remainder by more than its dividend as the dividend.** PNG lost
  the bound the remainder was keeping.
- **Shifting a short natural for division by a constant power of two.** Nothing
  on inflate or PNG. A long one is shifted, 13 times faster than dividing it.
  Reading a constant through a conversion to a class it fits worked, since every
  rule then sees it.
- **Printing a natural two digits at a time.** Not built. In the library, it
  adds a table and a second division to each 6502 image that prints a number.
  In machine IR it needs another pass over loops.
- **Bounding a list's length by addressable memory.** Rejected twice:
  checksum's loop ran 19% slower from where it then fell in the image.
- **Building each round's list in the buffer the round before built.** It had
  to prove that both lists have elements of one width, that the round only
  reads the list, and that nothing keeps it. The first version missed the
  width and wrote past the buffer. Keeping the last large block released, in
  the allocator, gains the same with no proof.
- **A Huffman first-level table of 8, 9 or 11 bits in inflate.** None beat 10.
- **Making a write to a list wait until something reads the list,** so that an
  element written twice is written once. richards, changed by hand, ran 10.9%
  fewer instructions, but no other benchmark writes and then reads or writes
  one index in one body. A pass for it was removed before, in 8e2477329.
- **Room to spare for a list that starts with a few elements.** 0.3% fewer
  instructions on conjugate-gradient and 0.6% more on access-log.
- **Carrying a fold through any loop that returns its list in a field,** as
  one over lines read is. It took at most 3 MB off a program, and particles ran
  17% more instructions: a fold of floats over a finished list computes several
  elements at once.
- **Storing lists that a branching recursion passes around as chains.** towers
  ran 36% fewer instructions, but first-search 2.8 times as many, and a tree
  walked onto two lists 7% more in 19% more memory.
- **Passing lists in fewer than three words.** Not built. Of 262 list
  parameters in the benchmarks 125 already pass two words, 84 are only read,
  or read and returned, and 53 are written or stored. It would take away 0.07
  words per 100 instructions, and 1.7 in parser-combinators, the most. The
  length cannot be read back from the buffer, which lists of different lengths
  share.

- **Merging the runs already in order when sorting.** Nearly ordered lists,
  with 1% of their elements moved, took 32% fewer instructions. But the
  code that finds the runs and stores where they end added 4% to 17% to the
  instructions that compile each program that sorts, and up to 7 KB to its
  image, and no benchmark sorts such a list. Asking only whether the whole
  list rises or falls adds about half of that.

### Memory

- **More lists of free blocks past the exact sizes, each for twice the size of
  the last.** concordance took less time, but save-load 14% more, since its
  blocks no longer came in the order of their addresses, and
  conjugate-gradient's peak rose from 277 to 323 MB.
- **Giving lists back to the system from 32 KiB, not 128.** group-by's peak
  fell from 695 to 490 MB, with bindings no longer sunk into a match of one
  arm, but the benchmarks took 3% longer on average and sorted-map 24%.
- **Not keeping freed large blocks.** nl-means's peak fell from 148 to 116 MB,
  but it took 37% longer.
- **Jumping from a freed large block to the end of what was used,** to pass
  fewer blocks in use when searching for room. concordance took 15% less time,
  but peak memory rose 72% on sat and 17% on concordance: the holes jumped over
  were not used again until the search came round. Bins find the holes without
  passing what lies between.
- **Splitting new blocks from whichever hole was found last,** rather than from
  one front. In a simulation of the allocations, sat's heap was 5.3 times as
  large and error-handling's 1.2 times.
- **Asking more blocks of a bin before the next,** in place of rounding sizes
  up. In the same simulation access-log's heap was 1.8 times as large.
- **Copying a new key of a map out of the input it is a slice of.** No less
  memory and no time gained: word-frequency reads its input whole, and
  access-log had little to let go.
- **A read onto a list the program passes, as an operation of the hosts.** The
  compiler already reads onto the list that the bytes are joined to, so it only
  added 1% to 2.5% instructions.
- **Building a table's rows while its lines are read.** csv-stats held 636 MB
  instead of 641 MB, since the rows are what is large.
- **Smaller list headers.** Not built. At 8 and 16 bytes, where they are 24, or
  48 for heap values, the live heap at the peak would be 61 MB less in
  csv-stats, 30 MB in records and 15 MB in deltablue and graph, 5% to 10% of
  each, and 12% to 15% less in scene, error-handling and concordance. The step
  from 48 to 24 alone is worth 46 MB in csv-stats. The branch
  buffer-derived-capacity built it once: code for each family of buffers
  replaces the variant, the block's size gives the capacity, and one word holds
  the live slots.
- **One source for each record of texts.** Not built, and the largest gain known
  for two programs. Pieces cut from one line could be one buffer and a 4-byte
  start and length each: up to 290 of 647 MB in csv-stats and 40% of
  group-by's lists. It needs a proof that every piece in a record is cut from
  one buffer, on each path that makes such a record.

## The 6502

- **An image near 64 KiB leaves the heap no room,** so anything that grows an
  image can stop a program fitting. A 16-bit compare and branch costs about
  ten bytes. One routine called from many sites is smaller than the same code
  at each.
- **Bytes written follow the heap's size.** Next-fit writes through the whole
  heap before it reuses what was freed. Growing the heap by a quarter of itself
  cut bytes written 46% for 2% more cycles.
- **A heap block must be whole words.** Blocks of an odd size ran into their
  neighbours' headers.
- **Rejected: taking the lowest block freed since the last allocation first.**
  10% to 28% fewer cycles, but 459 bytes more in every image. It is the next
  gain once it is cheap in bytes.

## Hashing

What each mixer adds to the instructions, or on wasm32 the fuel, of the
multiplication modulo 2^64 that `Map` used before, which has collisions under
every seed:

| Mixer                               | `k-nucleotide`, x86-64 | 5,000 strings, x86-64 | `tally-update`, wasm32 |
| ----------------------------------- | ---------------------- | --------------------- | ---------------------- |
| Polynomial modulo 2^61 - 1 (chosen) | 36%                    | 9%                    | 24%                    |
| Folded 128-bit product              | 4%                     | 4%                    | 26%                    |
| SipHash-1-3                         | 82%                    | 23%                   | 77%                    |

- **The last word needs no multiplication.** The table was measured when each
  word was added before the multiplication. Adding it after gives a polynomial
  of one degree less, and a key of one word is only added to the secret point.
  That took 9% of the instructions off `k-nucleotide` and 7% off `lru`, with
  as few places examined for numbers that count up.
- **An index filled to half at every size** raised peak memory by 57% on
  `datalog` and 59% on `reconcile`. Kept below half only up to a megabyte, it
  ran 14% cheaper on `lru` and 9% on `k-nucleotide`, counting a branch miss as
  60 instructions. Below half matters: 2^n keys fill exactly half. Doing the
  same for the first index of 16 places made `baskets`, which fills many small
  maps, 7% dearer.
- **Four-byte entries in an index filled to half** leave no room for the bits of
  the digest that growing needs, so it hashes every key again. By the same
  count `k-nucleotide` ran 2% cheaper and `reconcile` 4%, but `datalog` cost
  16% more and `cd` 39%. A map of 2^n keys has as many places under either
  limit, so many maps gain nothing from the lower one.
- **Choosing between a key's first two places without a branch** halved the
  branch misses of `k-nucleotide`, but added 11% to its instructions and 12%
  to those of `lru`.
- **A folded product has a weak difference even with a secret multiplier.**
  Over every state and odd multiplier of 8 to 12 bits, a word and its
  complement collided with probability near 2^(-0.43 bits), which would be
  2^-27 at 64 bits. A public multiplier cancels more often still. That is why
  the polynomial is used, though the fold costs far less on x86-64.
- **A 61-bit point costs more than its proof is worth on wasm32.** It takes a
  whole 128-bit product, which wasm32 has no instruction for, and added 52% to
  `tally-update`. On x86-64 it added 39% to `k-nucleotide`, little more than
  the 31-bit point's 36%.
- **What a key's `hash_into` inlines counts too.** Writing a large natural as
  a list of words put more copies of the mixer into every caller. A lookup and
  an update of one key then no longer shared a digest, and `tally-lookup` ran
  37% more fuel than with a call for the rare case.
- **A mixer has to be judged on numbers that count up, and on many seeds.**
  The polynomial alone averaged up to 900 places examined for each insertion,
  under about 1% of seeds. One multiplication after it looked fine on 1,000
  seeds and still reached 600 places on one in 50,000. Two multiplications
  stayed below 4 places on all of 300,000.
- **Constant evaluation pays for each hash.** A closed map of naturals is
  built once up to 248 keys, where it was up to 267.
- **A map's index reads the digest's high half,** which its entries keep, so
  growing the index or closing a gap in it moves entries without reading a
  key. The high half times the number of places, shifted down by 32, names the
  place. Turning the digest by the size of the index instead took 7% more
  instructions over the programs that hash most.

## Sorted maps

`SortedMap` was an AVL tree. As a B+ tree it reads fewer blocks for each key, so
large maps of small keys take 30% to 55% less time for more instructions. In
return `concordance`, which has text for keys, takes 10% longer, and images that
use a map grow by 3 to 9 KB. What was tried within it:

- **16 items to a node.** 24 took 5% less time on `timers` and `sorted-map`, but
  more memory on both `sorted-map` and `concordance`. 32 took 20% more time and
  memory on `concordance`.
- **Splitting a node into two slices of its list.** The buffer keeps the items of
  both halves until each is written, and an item kept twice is copied when it
  changes. `concordance` took 46 MB instead of 32.
- **Binary search in a node.** 6% to 8% fewer instructions, and 5% less time on
  `concordance`, but 18% more on `timers` and 12% on `sorted-map`, from
  mispredicted branches.
- **Filling the root by one more item before it is split,** in place of splitting
  under a new root at the next insert. It wrote the code of a split twice.

## Compiling

- **Decide once, not per loop or per site.** Working out which loops borrow
  per loop cost the wasm32 float programs up to 71% more compiling. Deciding
  spills is the exception: per function beat the whole program by 7.5%.
- **Lay a known list of naturals out as data.** Built a push at a time, it was
  most of gzip's image and compile.
- **Region planning and range checks must read a `Claim` as scalar work.**
  Until they did, mandelbrot ran 6.6% more instructions.
