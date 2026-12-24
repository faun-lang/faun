# Optimizing

How to choose an optimization, and what earlier attempts taught.

## Choosing one

Start with a hot loop and ask what a good hand-written version would leave
out. Prefer removing a traversal, a copy or a large live buffer to tuning
instruction placement.

```sh
faun census --code -o code.json "$p" -- 1000000   # operations executed, by function
faun census -o heap.json "$p" -- 1000000          # allocations and lifetimes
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
- **Shifting a natural for division by a constant power of two.** Nothing on
  inflate or PNG. Reading a constant through a conversion to a class it fits
  worked, since every rule then sees it.
- **Bounding a list's length by addressable memory.** Rejected twice:
  checksum's loop ran 19% slower from where it then fell in the image.
- **Building each round's list in the buffer the round before built.** It had
  to prove that both lists have elements of one width, that the round only
  reads the list, and that nothing keeps it. The first version missed the
  width and wrote past the buffer. Keeping the last large block released, in
  the allocator, gains the same with no proof.
- **A Huffman first-level table of 8, 9 or 11 bits in inflate.** None beat 10.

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

## Compiling

- **Decide once, not per loop or per site.** Working out which loops borrow
  per loop cost the wasm32 float programs up to 71% more compiling. Deciding
  spills is the exception: per function beat the whole program by 7.5%.
- **Lay a known list of naturals out as data.** Built a push at a time, it was
  most of gzip's image and compile.
- **Region planning and range checks must read a `Claim` as scalar work.**
  Until they did, mandelbrot ran 6.6% more instructions.
