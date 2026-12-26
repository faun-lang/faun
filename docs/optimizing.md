# Optimizing

## Inspecting a program

```sh
faun census --code -o code.json "$p" 1000000      # operations executed, by function
faun census -o heap.json "$p" 1000000             # allocations and lifetimes
faun emit barb "$p"                               # repeated traversals
faun emit machine "$p"                            # copies and checks in loops
```

The [probes](../src/cli/tests/probes) named `family-spelling`, such as
`count-fold` and `count-filter`, write one computation several ways.

Don't recognize a program in this repository by its name, text or input, or
compute its result in advance for the sizes measured. Don't remove a check, an
error or a release of memory. Don't rewrite a program to make a change to the
compiler look better.

## Measuring changes

Run `just compare` to compare the working tree, including uncommitted changes,
with local `main`. It needs Python 3.9 or later. For example:

```sh
just compare HEAD           # uncommitted changes
just compare origin/main    # a branch, tag or commit
just compare HEAD --quick   # omit bulk builds of probes and workloads
just compare HEAD --all     # show every change
```

Both compilers build the same examples, [probes](../src/cli/tests/probes) and
[workloads](../src/cli/tests/workloads). The report counts byte-identical images
and distinguishes changes that leave the size alone. It lists the largest
increases and decreases per metric. For a changed probe such as `probes/count-fold`,
inspect its code with `faun emit target src/cli/tests/probes/count-fold.fn`.

The three optimization cases track hoisting a list out of a loop, avoiding a
copy of a previous list and vectorizing a blur. On x86-64 Linux, `faun census`
counts executed machine IR operations, block copies, heap acquisitions and
peak live bytes for three stdin workloads. With `sim65` or `Mesen` on the path, the
corresponding 6502 or NES tests also measure cycles. The 6502 ladder measures
work beyond a matching input reader. Tiny programs such as Hello World have
separate unit tests with absolute size limits.

The first comparison builds the base in a temporary directory. Later runs reuse
its measurements under `target/compare`. The working compiler is rebuilt by
Cargo as needed. Both revisions need to support the current test harness.
`target/compare/latest.json` contains both sets of measurements. The PR check
publishes this file and a summary. Correctness tests and size budgets run
independently of the comparison.

- To measure how programs run, use `just bench faun` in
  [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks). It measures
  time, instructions, memory, size and compile time on x86-64 Linux. Its README
  explains how to point it at this checkout.
- To find programs that got much worse, run
  `faun-fuzz run --incumbent OLD/faun`. It compares fuel and memory on
  [random programs](../src/fuzz/README.md), on wasm32.

A program that runs fewer instructions can still take longer. A `rep movs` or a
`memory.copy` counts as one instruction however long the copy is, and fewer
instructions can form a longer dependency chain.

## What helped

- **A change in Barb or machine IR reaches every target.** Comparing naturals
  as words helped on three targets, and so did folding a known shift,
  conversion, comparison and branch.
- **On x86-64, look at moves and spills before reference counts.** Moves and
  spills were a fifth of inflate's instructions. Only five registers survive a
  call. If a loop needs more values than that after a call on a cold path, it
  spills some, and the spill can end up on the hot path.
- **Load spilled values before a loop only if it is a counting loop.** A loop
  that probes a hash table runs about one round each time it is entered, so
  loading before every loop made the tally probes slower.
- **Before a loop, move values out of the registers its instructions need.** On
  x86-64, `mulx` reads a factor in rdx. A value that was in rdx when the loop
  started was moved away and back in every round. Moving it once, before the
  loop, saved up to 8.6% of the instructions of probes that hash or sum.
- **If every path spills a value, store it once, at its definition.** The store
  runs as often as one beside each call would, and takes less code.
- **Split counted walks.** Without it, probes burn up to ten times the fuel on
  wasm32.
- **Recognize a count of bits on every target.** When Barb recognized it only
  for targets with the instruction, it inlined the body on the others, and
  code that called it ran 2.4 to 4.3 times as long.
- **Return a constant from `a & b` where `a` is false,** so the selector can
  thread the edge. It changes the software floats' shape, so run `just bless`
  after, or the float programs run a thousand times longer.
- **Test for a leaf before a recursive call.** This saves a call for each leaf
  of a tree, but only if one path makes two of the calls or a loop makes them.
  A function that returns the type it destructures must keep its calls, or a
  sorted map copies each node it updates.
- **Take totals of bytes in runs that start from nothing.** Sums, sums of
  sums, the least, the most and joined bits of bytes ran 4 to 20 times as fast
  sixteen at a time. The loop's state takes each run's totals after it, so its
  own width and where it started do not matter to the lanes. Lists of under 16
  bytes pay about half a nanosecond for the test.
- **Search for two bytes side by side as one.** Most texts have the first byte
  of a word everywhere and its rarest pair almost nowhere. Splitting at two
  bytes or more ran twice as fast, and finding a rare word with `regex` six to
  eight times as fast.
- **If a hot function counts references, look at its rare paths.** If any path
  consumes a list, the function owns the list, so every call claims and
  releases it. A `fold_right` that copied the list, run 21 times in 166,526
  calls, cost zstd's decoder 13% of its instructions.

## Rejected, and what each would need

### Instructions and registers

- **A small constant as a move instead of `push`/`pop`.** 0.9% to 1.4% fewer
  instructions, no fewer cycles, and larger images. Tried three ways.
- **Testing a natural's tag in place instead of copying first.** 1.8% more
  instructions on inflate. The copy is the allocator moving the value off the
  next edge.
- **Counting a read after an inner loop as a read by the outer loop,** when
  choosing what to spill before the outer loop. queens ran 6.8% more
  instructions, strsort 2.3% and inflate 0.8%.
- **A peephole joining a copy and the sum after it.** It never matched: only
  allocation can put a sum's result in another register.
- **Merging branches on one condition by computing everything each
  returned.** 6% slower on the tally probes. Compute only the results that are
  read after the merged branches.
- **Spilling at a loop's head everything the loop never reads.** 2.9% fewer
  instructions on inflate, but the sort probes ran 8% slower: an inner loop's
  head wrote its outer loop's values every round.
- **Loading before every loop the values that all paths through it read.** The
  tally probes ran 1% to 2.6% more. Whether this pays depends on how many
  rounds the loop runs.
- **Moving a displaced value to a register only calls overwrite.** 40 programs
  ran up to 4% more, where calls are rare or beside a call anyway.
- **Allocating registers twice, to learn where values are at a back edge.** Up
  to 42% more compiling. It needs allocation per function.
- **Giving up a claim to a natural by a call.** Images 11% to 14% smaller, but
  `count-u64` ran 13.9% more when its counter landed in another register. It
  needs layout and allocation that do not read the code around a loop.
- **Testing whether a value is static data only after testing its count.**
  Fewer operations, but 2% to 4% more instructions on x86-64, from moves on the
  path every claim takes. Testing for the last claim first worked. Measure each
  version of code that runs this often.
- **Reversed-copy loops for scalar runs on wasm32.** Modules up to 4.3% larger
  for a few percent of fuel. They are on 64-bit targets only.
- **Writing a round that can only be the last without a loop.** richards ran
  1.6% more instructions, and no other program changed.
- **Choosing without a branch what a later branch tests,** where the branch is
  on a loaded number. edit-distance ran 2.7% fewer instructions, but cd 5.9%
  and dijkstra 4.9% more, since both arms then run. It needs a measure of how
  often such branches are mispredicted. The distance between two loaded numbers
  is still computed without a branch, because it doesn't show which number was
  greater, so no later branch can depend on that.
- **Keeping the branch if the value it chooses is part of an address.**
  camera-pipe ran 0.7% fewer instructions but took 2.8% longer.
- **Keeping the branch that tests whether a value is still in the same block,**
  since a branch predictor gets it right. Only richards changed, and its time
  stayed the same.
- **Negating a small integer in one signed word,** the way sums of integers are
  computed. Both versions need a test that costs as much as the one branch a
  negation has. Signed words are used only for a run of branches that tests
  three signs or orders, or two after rounding a float.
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
  for no gain. Copy a helper only if reading it once finds a computation to
  lift.
- **Following any field-less known value, such as `[]`, as a construction.**
  It copied functions for no gain and unrolled md5's digest four times. Follow
  only a construction built in a body run more than once.
- **Specializing a large definition to fold one known bit.** Two 18.5 KB copies
  of the deflater's `block` differed in two constants. A copy is kept only
  where it is at most 256 in size, or costs at most three quarters of its
  original. A limit of 64 raised fasta's 6502 memory 19%.
- **Computing a recognized append directly in constant evaluation.** 9% more
  compiling. Folding a list built at its end is quadratic, so `List.repeat`
  stays built from the end.

### Ranges and lists

- **Range analysis between the passes in Barb.** Up to 174% more compiling, and
  no program faster by more than half a percent.
- **Rewriting a remainder by more than its dividend as the dividend.** PNG lost
  the bound the remainder was keeping.
- **Shifting a natural for division by a constant power of two.** No change on
  inflate or PNG. Reading a constant through a conversion to a class it fits
  worked, because every rule can then use the constant.
- **Bounding a list's length by addressable memory.** Rejected twice:
  checksum's loop ran 19% slower because its position in the image changed.
- **Building each round's list in the buffer of the round before.** This needs a
  proof that both lists have elements of one width, that the round only reads
  the old list, and that the list isn't used later. The first version didn't
  check the width and wrote past the buffer. When the allocator keeps the last
  large block that was released, the gain is the same and needs no proof.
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
- **Trying more blocks of a bin before the next bin,** in place of rounding
  sizes up. In the same simulation access-log's heap was 1.8 times as large.
- **Copying a new key of a map out of the input it is a slice of.** This saved
  neither memory nor time. word-frequency reads its whole input at once, and
  access-log had little input that it could release.
- **A read onto a list the program passes, as an operation of the hosts.** The
  compiler already reads onto the list that the bytes are joined to, so it only
  added 1% to 2.5% instructions.
- **Building a table's rows while its lines are read.** csv-stats held 636 MB
  instead of 641 MB, since the rows take most of the memory.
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
- **The size of a heap block must be a whole number of words.** Blocks of an
  odd size overlapped the headers of the next ones.
- **Rejected: taking the lowest block freed since the last allocation first.**
  10% to 28% fewer cycles, but 459 bytes more in every image. Try it again if
  it can be written in fewer bytes.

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
- **A 61-bit point is too slow on wasm32 for the better bound it gives.** It
  takes a whole 128-bit product, which wasm32 has no instruction for, and added
  52% to `tally-update`. On x86-64 it added 39% to `k-nucleotide`, little more
  than the 31-bit point's 36%.
- **The code inlined from a key's `hash_into` matters too.** Writing a large
  natural as a list of words put more copies of the mixer into every caller. A
  lookup and an update of one key then no longer shared a digest, and
  `tally-lookup` ran 37% more fuel than with a call for the rare case.
- **Test a mixer on numbers that count up, and with many seeds.** The
  polynomial alone averaged up to 900 places examined for each insertion, under
  about 1% of seeds. With one multiplication after it, 1,000 seeds showed no
  problem, but one seed in 50,000 still reached 600 places. Two multiplications
  stayed below 4 places on all of 300,000.
- **Each hash uses some of the budget of constant evaluation.** A closed map of
  naturals is built at compile time up to 248 keys, where it was up to 267.
- **A map's index reads the digest's high half,** which its entries keep, so
  growing the index or closing a gap in it moves entries without reading a
  key. The high half times the number of places, shifted down by 32, names the
  place. Turning the digest by the size of the index instead took 7% more
  instructions over the programs that hash most.

## Compiling

- **Analyze the whole program once instead of each loop or site.** Deciding for
  each loop whether it borrows cost the wasm32 float programs up to 71% more
  compiling. Spills are the exception: deciding them per function beat the
  whole program by 7.5%.
- **Lay a known list of naturals out as data.** Built a push at a time, it was
  most of gzip's image and compile.
- **Region planning and range checks must read a `Claim` as scalar work.**
  Until they did, mandelbrot ran 6.6% more instructions.
