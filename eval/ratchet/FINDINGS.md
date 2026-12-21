# Ratchet findings

Lessons the measurements have taught, for whoever tries the next idea. Read
the rejected experiments before repeating one: each says what it cost and
what would have to change first. [log.tsv](log.tsv) has every evaluation
with its score and verdict, the commit history has what was merged and what
it gained, and `just eval::standings` writes where Faun stands beside C today.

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
  Counted on 8 December 2026 with callgrind, in the image the ratchet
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

## Unexplained

- PNG decoding ran 0.9% more instructions with borrowed loops, though
  inflating ran 1.3% fewer. The rise is in the unfiltering walks.
- A wider fold made the 6502 sort write 1,508 bytes instead of 804 with
  the same output and frames. Following a number to a word only from an
  address avoided it. The cause was not found.

- A constant the compiler passes down cost inflate 3% over passing it by
  hand.

## About the measures

- **x86-64 is measured at x86-64-v3 from series 22.** Moving the default
  from x86-64-v1 changed one image of 141: probe-bits, 47.6% fewer
  instructions and 96 bytes smaller, from `popcnt`. No workload calls
  `fma`, `product_error` or a count of ones, so the rest built the same
  bytes.
- **The x86-64 C twins are built at x86-64-v3 from 2026-12-15.** Faun's
  standing beside C moved from 0.86 to 0.89 of C's instructions in the
  geometric mean, and from 1.13 to 1.10 of its size. The twins gained most
  in floats and hashing: n-body ran 22% fewer instructions, mandelbrot
  19%, sha256 17%, and inflate and k-nucleotide 5%. Faun's own counts did
  not move.
- **Elapsed and processor time are unusable on a busy machine.** They
  reported programs 50% to 80% slower whose instructions had not changed.
  Only interleaved runs, asked for both, agreed.
- **A loop's alignment moves time and cycles with the work unchanged.**
  A hot loop that moved 30 bytes ran 1.3% more cycles on fewer
  instructions. This is placement, not work.
- **Instructions are not cycles.** Dividing by a constant with a
  multiplier counts 9% to 13% more instructions on the walk probes and
  runs a third fewer cycles. Faun's instructions are simpler than C's:
  inflate at 13 times C's instructions was 6.7 times its cycles.
- **x86-64 resident memory moves a page with the image's length.** The
  writable segment starts at the same place in its page as in the file,
  right after the text, so data and globals straddle a page boundary for
  some lengths of text: mandelbrot's image 8 bytes shorter held 36 KiB in
  place of 32, a 12.5% worse cell for no change in what it does.
- **Resident memory from `wait4` is rounded** to a quarter of a megabyte
  on this machine, so `eval/measure.c` counts the page tables.
- **Memory measures where an arena ends, not only what a program holds.**
  A buffer that doubles past a 512 KiB arena on x86-64 swings a cell by
  30% either way with the size. This is why a memory past its slack is
  measured again at three quarters of the size.
- **Fuel weighs a buffer lightly.** The interpreter charged
  `List.range(48).fold` 12% over the hand loop where x86-64 ran 3.4 times
  the instructions. Compare a fuel test of something left unbuilt with
  the hand-written loop, not with a ratio.
- **A cached incumbent compiler can be stale.** Exports share one target
  directory and `git archive` gives every file its commit's time, so
  cargo can take an older build as fresh. Delete
  `~/.cache/faun-ratchet/bin/<commit>` and touch the export's files. The
  evaluator is protected, so a fix is a pull request of its own.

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

## From the investigations before the ratchet

The n-body, spectral-norm, JSON and x86-64 code generation notes are in
the history. What they taught:

- **Writing a list in place needs to know the buffer is unshared
  statically.** In n-body, in-place `map` and fusing took a step from 866
  cycles to 413, and removing the fifteen run-time uniqueness tests took
  it to 309. Removing index checks and a natural step counter moved
  nothing: those branches were all predicted.
- **Raising the flat aggregate budget without stack-passed arguments**
  only moves the boxing into fitting the call.
- **Hand-unrolling n-body to five bodies and a fourfold inlining budget
  both fell short.** A rewrite of one benchmark's source is not evidence
  of a compiler improvement.
- **No FMA contraction and no approximate reciprocal square root.** Both
  change rounding, and Faun's float operations are correctly rounded.
- **A float operation left in software dominates everything.**
  `F64.of_nat` rounding in software was four fifths of spectral-norm.
  Claiming `of_nat` itself was rejected: a claim takes and returns
  patterns of one format, so a natural of any size would need a new
  operand kind. It is written as a claimed subtraction instead.
- **A list is a buffer, not a linked list.** `List.join` built from the
  right copied the whole result for each piece: 153 s where building from
  the left takes 0.25 s. The same for `[x].concat(built)` in a loop.
- **A join puts a short sequence before a longer one in place only where
  the second is strictly longer.** Allowing equal lengths made a stream's
  chunks grow at both ends and took JSON parsing's peak from 90 to 127
  MiB.
- **A `Map` to index an object's nine members was slower** than comparing
  the names, and took twice the memory.
- **An unchecked `Str` slice measured no faster** than a checked one.
- **Recursion over a long input overflows the stack.** Decoding 20,000
  records went 20,000 frames deep until the walk was a loop.
- **Counting claims in place costs size.** It took up to 11% off the
  instructions of programs that count much and made their images 20% to
  60% larger, so a target short of room for code, the 6502, counts by calls. Keeping a count out of line
  where its use is cold would take back much of the size.

## Naturals of a program's own

- **A conversion walked a unit at a time.** A program's own `Count : [None, More(Count)]` had its sum, product, comparison and length recognized, but `of_nat` and `to_nat`, between it and `Nat`, each ran some 37 instructions a unit on x86-64. Recognized as the number passed, by the same equations read with both types' constructors as zero and successor, the `own-natural` probe runs 3.3 million instructions where it ran 533 million, what its twin in `Nat` runs. No suite program changes.

## Reading from a list that stays as it is

- **A row read from a borrowed list took a claim.** `rows.get(y).get(x)` claimed the row and gave it up for every cell, some 50 instructions where reading the row once costs 23. A list or cell read from a list the function borrows, or one a loop carries round unchanged, is now borrowed too, through a branch whose arms all yield such values: the `grid-get` probe runs 38% fewer instructions on x86-64, 113.5 million against its twin's 94.6 million, the examples repository's game of life 21% fewer, and perft 1.1% fewer in an image 1.5% smaller. Score 0.9958 with the conversion above.
- **A claim taken later cost more than one taken at the read.** Taking the claim only where a borrowed value is at last handed on put it between what was worked out after the read: the 6502 `deal` probes compiled 10% more instructions and ran 0.07% more cycles for one claim moved six instructions down. A borrowed value whose last use in its region takes a claim is claimed where it is read, and that use moves the claim, as before.
- **A branch between two laid-out lists is laid out.** Counting such a result as borrowed made yielding it out of a second branch claim it, where nothing had: spectral-norm and n-body 0.4% to 0.7% larger. Its claims count nothing, so none is written.
- **Naturals read the same way gained nothing.** Borrowing a natural read from a borrowed list too, with a natural constant counted as laid out, moved the examples by 0.3% either way (quicksort 0.7% more instructions) and was not kept: the naturals a list holds are mostly bounded, and a bounded natural's claims are already dropped.
- **perft's cycles are further from C than its instructions.** Measured alone, at depth 3 it runs 3.5 times C's instructions and 5.6 times its cycles, and at depth 4 2.5 times and 3.7 times: 4.4 instructions a cycle against C's 6.9. Branch misses are not it, 8 million in 2.5 billion cycles at depth 4. By cycles: `played` 15%, `ray` 14%, `stepped` 13%, `List.find` 9%, `List.filter` 8%, the folds 9%, `flat_map_into` 7%, giving up and taking buffers 8%. What holds the cycles in `played`, `ray` and `stepped` has not been read instruction by instruction.

## Finding the arm of a tag

- **perft is bound by its taken branches, not by loads and stores.** At depth 4 it retires 1.78 billion taken branches in 2.6 billion cycles where its C twin retires 0.46 billion in 0.84 billion, one instruction in six against one in eleven, and 43% of its pipeline slots wait on the front end against C's 7%. Store-to-load forwards are 17 times C's and cost little: 4.5% of slots wait on the back end. Read from the branch records (`perf record -b`), half the taken branches are conditional jumps, a fifth jumps, and calls and returns 27%.
- **A quarter of them were one match.** `stepped` matches a direction, eight tags tested in turn, and its tests were 24% of all taken branches. Halving the arms instead, three tests for any of eight, runs perft 2.4% fewer instructions with a tenth fewer taken branches. It is done where every constructor has an arm of its own and there are at least eight.
- **Four arms are not worth a search.** Searched, the `tag-tags` probe ran 11% longer on x86-64 and 10% on wasm32: tested in turn, its first test is one the code before the match had already made, and a search starts from the middle. Arms of four to seven moved perft by nothing.
- **A derived equality of an enumeration was a match inside a match**, 4,096 arms for a chess board's squares, 1.3 KB of tests. Recognized by running the definition on every pair of cases, it is one comparison: perft's image is 1.8% smaller on x86-64 and 3.5% on wasm32, and it compiles 2.5% fewer instructions.

## Dividing by a natural nothing bounds

- **A bounded dividend is enough.** `at % width` and `at / width`, with `at` a position in a list and `width` read from the arguments, each called the natural division routine. Testing the divisor against the power of two above the dividend's bound, and dividing machine numbers below it, runs the `cell-split` probe 17% fewer instructions on x86-64 in an image 16% smaller.
- **Only where that power is an immediate.** A position is bounded by 2^47, which on wasm32 and the 6502 is a natural constant: tested against it there, the probe burned 18% more fuel on wasm32 and ran 2% more cycles on the 6502. The first run of the machine schedule is told the target's word for this.
- **It is a tenth of the blur benchmark, not most of it.** A blur over a width from the arguments ran 251 million instructions for 256 squared sixteen times and runs 227 million, still 216 a pixel. The rest is nine reads each with its own bounds check and default, conditions joined by `&` held as 0 or 1 and tested again, and sums and comparisons against the unbounded width.

## Building a list where it is joined

- **A walk joined to a list can build at that list's end.** A definition that only appends to a parameter and returns it gives the same list from any start, so `out.concat(walk(..))` passes `out` in place of the empty list. The `join-walk` probe runs 60% fewer instructions on x86-64 and 37% less fuel on wasm32, as its hand-written twin does.
- **It cost perft 3.2% on x86-64, all in the allocator.** Every function of perft runs the same instructions; requests to the three shared slots for short sequences of numbers that find none free went from 101 thousand of 204 thousand to 213 thousand of 215 thousand. A castle move was built in a list of its own, which took the free slot and gave it back at the join. Appended to the move list instead, it grows that list, which takes the slot and holds it while the legality filter builds 107 thousand short lists of squares, all now from the arena.
- **The slots are zero-sum between programs.** Giving a slot only to a list that holds nothing yet runs perft 3.8% fewer instructions, and fannkuch-redux 3.5% more, sort 1.5% more and the `step-result` probe 6.2% more, lowering resident memory 11 to 13% on queens and the sort and text probes: no change by score. Four slots in place of three changed perft by 0.1% and grew every image. Neither is kept.
- **`respond`'s strings are not built by appending.** Its digits are pushed in front of a list, its joins grow a `Str` behind its one-field wrapper, and `quoted` is not a walk. Seeding reaches none of them.

## Splitting a text

- **The cost was the library's spelling.** `Str.split` built each piece a byte at a time in front of a list, reversed it into another, and reversed the list of pieces. Counting the piece's bytes and taking that many from where it began makes a piece a part of the text's buffer. The Goose `strlist` benchmark runs 35% fewer instructions in an image 8% smaller, `words` 23% fewer and `respond` 10% fewer.

## Matches of many arms

- **There are few.** In optimized Barb, matches of four or more arms: perft eight of 6, one of 8 and one of 64; png nine of 4, fifty-seven of 5 and one each of 6, 8 and 11; gzip one of 8; the Goose `calc` and `interp` two of 4 each and `records` one. No other program of the suite or of the Goose set has any.
- **Almost none is a table of constants.** Matches of three or more arms that are all constants: 57 in png, one definition (channels for a colour type) copied 49 times and run once an image, and none anywhere else. perft's eight arms of `stepped` differ in their tests and in adding or subtracting, not in constants alone. A value table would take about 2 KB off png's image and move no speed measured.

## Comparing with a natural nothing bounds

- **The comparison is already cheap.** Testing a natural against the power of two above a bounded number's bound and comparing machine numbers below it, as division does, ran the Goose `blur` 6.5% more instructions in an image 1.4% larger: comparing two naturals costs less than the test. Not kept.

## A list built backwards

- **A tokenizer written with linked lists was a cliff.** Each byte pushed in front of a word, the word reversed where it ends, pushed in front of the words, those reversed at the end: `Str.split` was written so until it was respelled, and `Str.lines` still is. The `pieces-reverse` probe ran 1.68 times its twin on x86-64, which counts a word's bytes and takes them from the text. Nothing measured the spelling once the library stopped using it: a respelling without a probe for what it replaced hides the cliff.
- **A run copied from a list is a part of it.** Where every push is of the element just matched off the source and the accumulator is otherwise only started again empty, reversed, or matched for being empty, the reversed accumulator is `take` of the source from where the run began. The probe runs 37% fewer instructions on x86-64 and 20% less fuel on wasm32, `Str.lines` 33% fewer, and k-nucleotide, which reads its input with `lines`, 2.7% fewer.
- **A part keeps its source.** k-nucleotide holds 3.9% more memory on wasm32: its lines keep the input's buffer, where each was a buffer of its own and the input could go.
- **A walk the frontend continues in a helper has two callers until the sweep.** `lines_into` falls through from one clause to the next by a definition of its own, `lines_into, going on`, which calls it with an accumulator that is not empty. Inlining leaves that definition behind, unreachable, so a pass asking what every caller passes runs after the sweep.
- **A rewrite that reads a walk must not read the operation it would write.** `take` is itself a walk pushing each element onto an accumulator it reverses: written as a `take`, it called itself for ever. A walk a recognized operation calls stays as it is.
- **An accumulator returned only reversed is appended to.** Where a walk's accumulator is only pushed onto, passed round, matched for being empty or reversed, and every caller starts it empty, each element is appended and the accumulator returned as it is. The `build-reverse` probe is then its twin: 5.4% fewer instructions on x86-64, 25.6% less fuel on wasm32 and 6.8% fewer cycles on the 6502, the `build` family's spread there 1.07 to 1.00. No Goose program moves.
- **It waited on a division.** With the rule the list's length bounds the counter, so `i * i % 1000` was of a number of two words, which on the 6502 went through a natural and back, some 12,000 cycles: the probe ran 83% more cycles until a number of several words was divided a word at a time.
- **`Str.split` can be spelled either way.** Written again as a tokenizer with linked lists, `split-words` runs 0.9% more instructions on x86-64 in an image 0.1% larger, and the Goose `strlist`, `words` and `respond` 1.0%, 0.5% and 0.4% more.
- **A fold fused into an effectful walk hid its accumulator.** `try_map` over lines read from a file is fused into the reader, where the list it builds is a field of the fold's state and no parameter, so the rule above saw no walk. Applied where the two are fused, with the seed empty there, group-by of the benchmarks runs 1.2% fewer instructions. The seed must be a constant to be fused at all, which a list is only after the last cleanup.
- **A group gathered in a map was reversed by a second walk.** `grouped` pushed each value in front of its group and reversed every group with `map_values`: the accumulators are values of a map, which no rule about a walk's parameter reaches. Spelled to append, group-by runs 12% fewer instructions and the `tally-grouped` probe 3.6% fewer on x86-64, with 20% less memory on wasm32. The `groups-reverse` probe keeps the old spelling measured.
- **A walk that returns a push as it is must stay backwards.** A walk reversing in one arm and returning `[x, *built]` in another appended in both, and printed `[1, 2, 99]` for `[99, 2, 1]`.

## A natural a loop only reads

- **Its conversions were most of what blur's width cost.** The Goose `blur` converted its width, a natural from the arguments, six times a pixel, each asking whether it was an object and calling where it was, and the calls on those cold paths kept the loop's values in memory. Read as a word once before the loop, which passes itself the same natural every time round, blur runs 20.6% fewer instructions on x86-64, 175 a pixel where it ran 216, and the `cell-split` probe 19% fewer.
- **Comparing a natural with a number below half a word needs no routine.** An object is more than every such number, so the order is known from which the natural is. Across the suite and probes 645 cells are better and 17 worse by at most 0.9%, images 0.7% smaller, the `state` probes 13% to 16% faster. On blur alone it counts 2.2% more instructions with less code: the loop falls differently in the image.
- **One test of the width and one division, where there were two of each.** Three things stood between: equal comparisons were forgotten at the branch between them, a constant of natural class was never a key so the two limits were two, and the two branches on the one test had a conversion between them. With each fixed blur runs 8.0% fewer instructions on x86-64, 161 a pixel, and the `cell-split` probe 20% fewer.
- **Sharing every calculation past a branch grows x86-64 images.** Kept available through its whole region and the regions inside, every repeated comparison, sum and conversion was shared: wasm32 ran 1.7% less fuel, and x86-64 images grew 1.3%, the largest functions 10%, with `sort` 3% slower. A conversion between an address and a word, or a tag bit, costs one instruction or none, and held across a branch with a call in it costs a saved register; a comparison read twice is set into a register and tested, where two comparisons each branch on the flags. So only what costs more than a register lasts past a branch: a product, a quotient, a comparison or conversion of a natural, a count, a float operation.
- **Reading through renaming conversions was worse.** Keying an address and the word converted from it as one value, and writing each conversion again, ran `fasta` 13.8% more instructions on x86-64.
- **A remainder beside its quotient is a product and a difference**, on a target that multiplies in hardware. On the 6502, where a product is a loop as a division is, the `walk` probes ran 29% more cycles, and on wasm32 `count-u64` 24% more fuel in the natural runtime's division of digits, so it is for targets with a wide multiply only.
- **What is left of blur** is a mask after each conversion of the word, nine reads each with its bounds check, and conditions joined by `&` each set to 0 or 1 and tested again.

## Asking whether a natural is an object

- **The test copied the natural first.** A conversion to one bit that only a branch reads was a copy to a second register and a mask of the copy, on x86-64. Testing the value where it is, one instruction for two, runs the suite 0.6% fewer instructions and the probes 3.3% fewer (`state` 10%, `power` 11%, `walk` 7%), in images 0.4% smaller, with no cell worse. The Goose `sum` runs 8.0% fewer and `records` 3.8% fewer.
- **What is left of `sum`'s 23 instructions a number**: the sum, the index and the count are each stored to the stack every time round, because a call on the cold path (the sum outgrowing a word) is in the loop, and whether the sum is an object is asked again after the addition to give it up.

## Sorting a list

- **The cost was the library's spelling.** The merge sort split its list at every level and merged in front of a list it reversed: 1,633 mappings and 183 thousand page faults to sort a million records. Merging neighbouring runs from the bottom up, out of one list into another of the same length, runs union-find of the benchmarks 47% fewer instructions and sort-shapes 33% fewer, and the suite's `sort` 40% fewer on x86-64 and 34% less fuel on wasm32 in 35% to 46% less memory. The sort probes run 4% to 6% more cycles on the 6502.
- **A position counted in a parameter of its own is a natural.** Nothing bounds it, so each write converted it and checked it at arbitrary precision: 2 billion instructions of 6.2 billion. Written as `left + right - middle` from the two indices the reads bound, it is a word.
- **A write to a list while one of its stored strings is held copies the list.** A list of short strings keeps them in its own buffer, and a string read from it is a view of that buffer, which claims it. Sorting runs of 8 by insertion where the list lies ran 9% to 13% fewer instructions on numbers and took 37 seconds for the 50,000 strings of `strsort`, 20 million page faults, though it counted only 16% more instructions: a block copy is one instruction. A loop that moves each of 20,000 such strings down one place takes 1.3 million page faults with any sort. Owning the view where a write to its list follows would cost 13 bytes; it is not done.
- **A sort of a constant list folds for fewer elements.** Worked out while compiling for 32 numbers and not for 40, where the sort over lists was for 64 and not for 128. Three expectations of 17 to 40 elements in the library grew its expectations 30 KB on the 6502, past the 64 KiB it addresses; they are tests of the compiler now.
- **Instructions hid it and page faults showed it.** The verdict was better and the flag was a 16% rise; the fault count beside it went from 57 thousand to 20 million.

## A loop's helpers

- **A float numeral spent a loop's inlining allowance.** Inlining prices a definition before anything folds, and charges the caller for what is copied inside a copy. The first numeral in a caller is `F64.of_decimal` and the conversion under it, 3,770 to 3,850 of the caller's 4,096 entries, all folded to a constant later. So the benchmarks' histogram kept `to_byte`, 45 entries, as five calls a pixel, and local-laplacian kept `far` and one `Image.at` of two. blake3 is another case: a copy of `mix` is 640 entries unfolded, and six of the eight spend the allowance.
- **The same accident keeps `F64.round_of_nat` a call, which is what its callers want.** Leaving a call on constants to the fold frees the allowance: local-laplacian ran 17% fewer instructions, but histogram 31% more and raytrace 10% more in an image 15% larger. The freed allowance copied `round_of_nat` whole, 1,820 entries a site, where as a call the range at six of histogram's seven sites selects its cheap clause.
- **A price before folding cannot tell helpers apart.** Counted with what they call, `to_byte` is 1,284 entries and `round_of_nat` 1,940; simplified, 184 and 377. So helpers are priced again after cleanup, where `Image.at` is 91, `far` 40 and `mix` 339.
- **Copying after cleanup, into loops that enter no other.** On x86-64 local-laplacian runs 17.3% fewer instructions in an image 0.8% smaller, histogram 12.5% fewer in one 1.5% larger, and the `widths` probe 38% fewer, 25% fewer cycles on the 6502 in an image 7.8% larger. Nothing else in the suite moves.
- **Copying into every loop costs size for nothing.** particles was 28.8% larger for 0.6% fewer instructions, raytrace 12% larger and cd 8.8% larger, each copy sitting beside an inner loop where the time goes. Only histogram lost by the narrower rule, 12.5% fewer where it ran 16.6% fewer: one of its two folds calls `widen` on a path it never takes.
- **A helper that enters a loop is that loop's one caller.** blur's `enter` passes its loop a start of 0 and the list's length. Copied to its two call sites, the loop had two callers, lost both facts and blur ran 10.5% more instructions. jacobi-2d ran 2.2% fewer with its `destination` copied, in an image 2.8% larger, and is left.
- **A wider copy for loops was worse by score** when every loop was visited: at 384 entries blake3 ran 16% fewer instructions, but perft was 2.3% larger on x86-64 and 4.6% on wasm32 for 1.3% fewer. Under the narrower rule blake3's rounds are not visited at all, because the loop also enters the walk that permutes the message, so two of eight `mix` calls a round remain.
- **Reading through a wrapper split a float's rank.** A copied rank ends in a choice of two `U64`, by the sign. Where a comparison followed in tail position, `reread` wrote it in both arms, and the machine tier, which reads the order from the choice, found no rank: cd ran 1.3% more instructions. With a match on one value in the only wrapper its type has left unread, cd is where it was, gorilla runs 4.3% fewer instructions and error-handling is 3.0% smaller; the 6502's `call_with_arguments` rung takes 163 cycles for 158 in 167 bytes for 171.
- **raytrace runs 4.4% more instructions and is not explained.** With the rank copied into its fold over the spheres, every rank is still read as a float comparison, but the machine tier also canonicalizes the nearest distance where it is stored, a test and a store that is never taken, each sphere. Called, the rank is read through the call and leaves nothing.
