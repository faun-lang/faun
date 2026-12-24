# Findings

Lessons the measurements have taught, for whoever tries the next idea. Read
the rejected experiments before repeating one: each says what it cost and
what would have to change first. The commit history has what was merged and
what it gained. Older entries give a score, one weighed mean of every
measure, and compare with C twins and an estimate of cycles; this repository
no longer computes those.

## What moves the score

- **A change in Barb or machine IR, which every target reads.** Comparing
  naturals as words and folding a known shift, conversion, comparison and
  branch each moved many cells on three targets.
- **A change on x86-64 alone rarely clears the neutral line.** x86-64 speed
  is one group among many, so a change there must take over 1% off every
  x86-64 program to move the score by a tenth of a percent. Edge threading
  for `a & b` took 10% off deflate and scored neutral four times. Judge
  such a change by its own workload, and say so in the log.
- **The suite's programs are small.** Its loops join few conditions with
  `&` or `|`, it compares no literal list, it holds no list of small tags,
  and inlining never runs out of allowance. A gain that needs one of these
  shows only on a probe or on the compression libraries.
- **On x86-64 the waste is moves and spills, not reference counts.**
  Counted on 8 December 2026 with callgrind, in the image the suite
  measures, at size 30000: of inflate's instructions, register moves were
  10.1%, loads from the stack 6.5% and stores to it 3.0%, 20% together. An
  earlier sample put moves and stack traffic at 43%. x86-64 keeps five
  registers across a call, so a loop holding more across a call on a cold
  path spills, and the spill can land on the hot path.
- **Loading at a loop's head what it reads, where the loop counts.** A
  loop that steps a parameter by an amount it does not change, and
  compares it, is expected to run many rounds; loading on entry what such
  a loop reads soon took 3.6% off mandelbrot, 1.8% off inflate and 0.4%
  off gzip. Loading at every loop's head cost the tally probes 3.6%: a
  hash probe runs about one round per entry. The estimate is read from
  machine IR, with no profile.
- **Giving up or claiming a run of elements in one routine** gained more
  than packing the elements did: fannkuch-redux ran 27% fewer instructions.
- **Counting what is already in memory.** Spilling at a loop's head what
  the loop never reads works when the count is the loop's live values over
  the registers, less what already waits in memory (Braun and Hack).
- **A value written where it enters memory**, not where it is made, in no
  deeper a loop, and decided per function.
- **One store at the definition where every path spills.** A value
  spilled beside calls on every path from its definition is written once
  either way, so a store at the definition runs as often and is less code
  than one beside each call: gzip's image 0.7% smaller, perft's 0.5%.
- **Splitting counted walks** pays many times over: without it probes burn
  up to ten times the fuel on wasm32.
- **Recognizing a count of bits on every target** and emitting it in the
  machine tier with shifts and masks. Recognizing it only where a target
  has the instruction let Barb inline the body elsewhere, and calling the
  body where there is no instruction ran 2.4 to 4.3 times as long.
- **Returning a constant from `a & b` where `a` is false** lets the
  selector thread the edge. It changes the software floats' shape, so run
  `just bless` after, or the float programs run a thousand times longer.
- **Arms that do the same merged into one, tried last**, and an
  enumeration's `index` and `at` recognized as its stored number. With
  both, 64 cases beat a number: a case is known to be below 64 wherever it
  is read.
- **Asking for a leaf where a walk calls itself** saves a call for each
  leaf of a tree. It pays only where one path makes two of the calls, or a
  loop makes them: a walk down a list calls itself in many arms and reaches
  one end. A walk that returns the type it takes apart must keep its calls,
  or a sorted map copies each node it updates.
- **A recursion adding to its own result compiled as a loop** is neutral
  on speed and worth having for the stack. Not down a tree: a step passing
  on a cell it read out of another stays a call, since the call borrows it
  and a loop would count a claim each round.

## Rejected, and what each would need

- **A small constant as a move instead of `push`/`pop`.** 0.9% to 1.4%
  fewer instructions, no fewer cycles, x86-64 images 0.9% to 1.5% larger.
  Tried three ways. It moves the count and not the program.
- **Inlining past the caller's allowance for cheap definitions.** 10% off
  inflate, neutral on the suite, 6502 images up to 1% larger.
- **Shifting a natural for division by a constant power of two.** Measured
  nothing on inflate or PNG. What worked later was reading a constant
  through a conversion to a class it fits, so every rule sees it.
- **Testing a natural's tag in place (`test $1`) instead of copying
  first.** 1.8% more instructions on inflate. The copy is the allocator
  moving the value off the next edge, not the two-operand tie.
- **A peephole joining a copy and the sum after it.** It never matched:
  only allocation can put a sum's result in another register (`lea`).
- **Merging a run of branches on one condition by computing everything
  every branch returned.** 6% slower on the tally probes, with claims
  taken and given up around values only later arms read. Compute only
  what is read after the run.
- **Spilling at a loop's head everything the loop never reads.** 2.9%
  fewer instructions on inflate, the sort probes 8% slower: an inner
  loop's head wrote its outer loop's values every round.
- **Loading at every loop's head only what every path through it reads.**
  It never loads more than reloading on use, yet the tally probes ran 1%
  to 2.6% more: the registers it takes move what follows a loop that runs
  once. Putting the loaded values back in memory where the loop is left
  cost them 2%. What decides is how many rounds the loop runs.
- **Moving a displaced value to a register only calls overwrite.** Where
  the calls are rare or beside a call anyway, a move replaces a store and
  a load: probe-writer ran 0.17% fewer instructions, but 40 cells ran up
  to 4% more (`power`, the tally probes 3%, sort 1.8%).
- **Allocating registers twice to learn what a back edge brings back.**
  Kept the gain but compiled up to 42% more. Allocating again only some
  functions miscompiled. It needs allocation per function.
- **Giving up a claim to a natural by a call.** Images 11% to 14% smaller,
  but probe-count-u64 ran 13.9% more: with less code before it, its
  counter landed in another register. Block layout and allocation read
  the code around a loop. Until they do not, a claim given up is counted
  in place. Taking a claim by a call was accepted.
- **Testing for a value laid out before the program runs behind the
  count's own test, where a claim is given up.** It saved the call, and
  every program executed fewer machine IR operations, but on x86-64
  interpreter ran 4.2% more instructions, expression-problem 2.8% and json
  2.1%: the join after the two tests got its values in callee-saved
  registers, with moves on the path every claim takes. Testing for the
  last claim first, with the call on that arm, and for the greatest count
  second kept richards' 13% and cost interpreter 0.2%. A join takes its
  places from the first block before it that calls nothing, so the shape
  of code this common is chosen by measuring it.
- **Making a write to a list wait until something reads the list, so that
  an element written again at the same index is written once.** richards
  changed by hand to write each task once, with its queues taken out
  first, ran 10.9% fewer instructions, 8.7% of which came from taking the
  queues out alone. In a scan of the suite's optimized Barb no other
  program wrote and then read or wrote one index in one body, except
  where `vacate` does so on purpose. A pass for it was removed before, in
  8e2477329. It would need a second workload. Most of richards' distance
  from C is elsewhere: with its queues linked through one list of packets
  it runs 43% fewer instructions than with every write made once.
- **Lifting every closed call into a constant.** It took numerals,
  `List.range(256)` and md5's table: mandelbrot's image grew 50% and its
  compile 30%. Lift only a chain that returns a structure, not a number,
  a flag or a list.
- **Folding numerals before inlining.** mandelbrot ran 17% fewer
  instructions, because helpers full of numerals stopped being priced as
  calls, but `F64.of_nat` was inlined whole with its cold rounding path:
  image 50% larger, compile 30% more. The fix is to inline only a
  helper's cheap guarded clause and call the rest.
- **Copying every helper passed a closed argument.** Up to 35% more
  compiling for nothing in the suite. Read the helper once with those
  parameters taken as closed, copy only where that shows a lift, and
  leave constants to the stage after.
- **Following any field-less known value (`False`, `[]`) as a
  construction.** Copied walks across the suite for nothing, 0.5% to 1%
  larger, and md5's digest unrolled four times. Follow only a
  construction built in a body run more than once.
- **Specializing a large definition to fold one known bit.** Two 18.5 KB
  copies of the deflater's `block` differed in two constants. A copy is
  kept only where it is small (at most 256) or costs at most three
  quarters of its original. A limit of 64 refused fasta's copies for its
  known strings and raised its 6502 memory 19%.
- **Range analysis inside the Barb schedule.** Up to 174% more compiling,
  6502 perft 17% larger, no program faster by more than half a percent.
  Rewriting a remainder by more than its dividend as the dividend lost
  PNG the bound the remainder was keeping.
- **Reversed-copy loops for scalar runs on wasm32.** Modules up to 4.3%
  larger for a few percent of fuel. They are on 64-bit targets only.
- **Taking the lowest block freed since the last allocation first, on the
  6502.** 10% to 28% fewer cycles, but 459 bytes more in every image, and
  two programs within 3 KB of the frames ran out of room. Starting the
  search there instead cost 210 bytes and more cycles. It is the next
  gain once it is cheap in bytes.
- **Bounding a list's length by addressable memory.** Rejected twice:
  checksum's loop ran 19% slower from where it then fell in the image.
- **A Huffman first-level table of 8, 9 or 11 bits in inflate.** None did
  better than 10, and a second level was not needed.
- **Answering a recognized append directly in constant evaluation.** The
  attempts went further instead of stopping sooner: 9% more compiling.
  Folding a list built at its end is quadratic, so `List.repeat` stays
  built from the end.
- **Building each round's list in the buffer the round before built,** as a
  pass over machine IR. A loop passed the buffer on instead of releasing it. It
  saved the system calls for a picture drawn each frame, but it had to prove
  that both lists have elements of one width, that the round only reads the
  list, and that nothing keeps it. Its first version missed the width and wrote
  past the buffer. Keeping the last large block released, in the allocator,
  gains the same with no proof and for every shape of loop.
- **Turning a map's digest by the size of its index,** so that its high bits
  name the place under the same mask. The turn varies, and took 7% more
  instructions over the programs that hash most. The high half times the
  number of places, shifted down by 32, gives the same place for less.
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
- **Mixing every word of a key fully before the next.** 6% more instructions
  over the same programs than turning the product by half a word, which already
  spreads every pattern of keys tried.
- **Copying a new key of a map out of the input it is a slice of.** It should
  have let the input go, but word-frequency reads its input whole and
  access-log had little to let go: no less memory, and no time gained.
- **A read onto a list the program passes, as an operation of the hosts.** The
  compiler already reads onto the list that the bytes are joined to, so it only
  added 1% to 2.5% instructions.
- **Room to spare for a list that starts with a few elements.** Once a list
  grew by as much as is copied, conjugate-gradient grew 2.4 times as many
  lists. That was one more element than fits, not the start: 0.3% fewer
  instructions there, and 0.6% more in access-log.
- **Nine lists of free blocks past the exact sizes, each for twice the size of
  the last.** They took concordance from 1.54x C to between 1.08x and 1.20x,
  but save-load from 1.38x to 1.58x, since its blocks no longer came in the
  order of their addresses, and conjugate-gradient's peak from 277 to 323 MB.
- **Carrying a fold through any loop that returns its list in a field,** as
  one over lines read is. It took at most 3 MB off a program, and particles ran
  17% more instructions: a fold of floats over a finished list computes several
  elements at once.
- **Building a table's rows while its lines are read.** csv-stats held 636 MB
  instead of 641 MB, since the rows are what is large. In group-by the lines
  would save 24 of 767 MB.
- **Smaller list headers, counted and not built.** A header is 24 bytes, or 48
  where the elements are heap values. At 8 and 16, by the lists alive at the
  peak of each program on 24 December 2026, this comes off the live heap:

  | program | lists | saved | of the peak |
  | --- | --- | --- | --- |
  | csv-stats | 2,001,115 | 61 MB | 9% |
  | records | 1,997,960 | 30 MB | 6% |
  | deltablue | 1,000,006 | 15 MB | 5% |
  | graph | 999,659 | 15 MB | 10% |
  | conjugate-gradient | 499,854 | 7.6 MB | 4% |
  | scene | 283,636 | 8.7 MB | 12% |
  | error-handling | 249,735 | 3.8 MB | 15% |
  | concordance | 144,609 | 2.9 MB | 12% |

  No other program saves 3 MB. The step from 48 to 24 alone is worth 46 MB in
  csv-stats and 6.5 MB in scene. The branch buffer-derived-capacity built it
  once: code for each family of buffers replaces the variant, the block's size
  gives the capacity, and one word holds the live slots.
- **One source for each record of texts, not built.** It is the largest gain
  known for two programs. Pieces cut from one line could be stored as one
  buffer and a 4-byte start and length each. A row of csv-stats would take
  about 88 bytes instead of 240, up to 290 of 647 MB, and a purchase of
  group-by 32 instead of 56, up to 40% of 695 MB in lists. It needs a proof
  that every piece in a record is cut from the same buffer, on each path that
  makes such a record, and a start and length that fit 4 bytes. One source for
  a whole list does not do: a reader's lines lie in chunks of 64 KB.
- **Writing a round that can only be the last without a loop.** Where a
  definition calls itself only with a constructor whose arm never calls
  back, that arm can be a definition of its own and the loop goes. It
  matched as meant in richards, which ran 1.6% more instructions, and
  moved nothing else.
- **Storing lists that a branching recursion passes around as chains,** where
  a definition that calls itself twice on a path takes and returns two or
  more. A chain is one word to pass and a buffer three, and towers ran 36%
  fewer instructions. Only two more of 371 programs changed, and one of them,
  first-search, ran 2.8 times as many. A tree walked onto two lists, the
  ordinary case, ran 7% more in 19% more memory: a link is a block of its own
  where a buffer adds one word. It took 325 lines. Passing the list in fewer
  words would help all of them.
- **Passing lists in fewer than three words.** Not built. Estimates over the
  81 benchmarks, from a script's classification of `faun emit machine`: of
  262 list parameters 125 already pass two words, since their start is always
  0; 84 are only read, or read and returned, and could be a pointer and a
  length; 53 are written or stored. That form would take away 0.07 words per
  100 instructions, and 1.7 in parser-combinators, the most. A pointer and a
  length for lists with one owner that are never taken apart from the front
  takes none away: those pass two words already. The length cannot be read
  back from the buffer, which lists of different lengths share.
- **Choosing without a branch what a later branch tests,** where the branch
  is on a loaded number. edit-distance ran 2.7% fewer instructions, but cd
  5.9% more and dijkstra 4.9% more, since both arms then run. It needs a
  measure of how often such branches are mispredicted.
- **Carrying the quotient of a carried quotient,** for `i / a % b` where `i`
  counts. The carries cost more instructions than the division they save,
  1.7% on bilateral-grid. It needs timing, as a division is many cycles.
- **Calling a guarded definition only for its large arm,** the small arm
  written at the call. No benchmark's instructions changed.
- **Proving that arms agree by a table of every value of the bits they
  test.** The bits it then combined cost more than the branches did:
  jacobi-2d went from 1.3 times C's instructions to 13.6 times.

## The 6502

- **An image near 64 KiB leaves the heap no room**, and anything that
  grows an image can stop a program fitting. A 16-bit compare and branch
  costs about ten bytes.
- **Shrinking an image can raise its memory.** Next-fit writes through
  the whole heap before it reuses what was freed, so bytes written follow
  the heap's size. The heap now grows by a quarter of itself from what it
  is first asked, which cut bytes written 46% for 2% more cycles.
- **A heap block must be whole words.** Blocks of an odd size ran into
  their neighbours' headers.
- **One routine called from many sites is smaller than the same code at
  each site**, which is what let binary-trees fit.

## Compiling

- **Decide once, not per loop or per site.** Working out which loops
  borrow per loop cost the wasm32 float programs up to 71% more
  compiling. Deciding spills across the whole program cost 7.5% more than
  per function.
- **A known list of naturals built a push at a time** was most of gzip's
  image and compile. Laid out as data, the image halved and the compile
  fell from 9.3 to 5.3 billion instructions.
- **Region planning and range checks must read a `Claim` as scalar
  work.** Until they did, mandelbrot ran 6.6% more instructions.
- **The byte ranges the suite needs come from its own arithmetic.** The
  machine tier states a byte range only for what a routine returns, not
  for every field of a byte type.
