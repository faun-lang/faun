# loops: numeric loops, from fusion and range facts to SIMD

Written 24 December. "Counted" means instructions at the benchmarks' quick size under valgrind, against the shared branch's compiler or, where it says so, the same build with the change switched off. "Believed" is marked. Almost nothing here was timed after the first set: two other agents' builds were always running.

## Landed on claude/magical-fermi-my52ah

First set, 23 December, five commits ending dad465d0b, about +930 -210 lines:
- bfe948090 An index's bounds prove that it does not wrap.
- 9293b90f5 What a loop's count is divided by is worked out before it.
- 4846ece08 Batches of floats may use the registers of batches of bytes.
- 8461e1bdf The terms of an ordered float sum are worked out in batches, and added in order.
- dad465d0b A negative Int is divided without rounding twice.

Counted: spectral-norm 0.485, fft 0.887, camera-pipe 0.984; no program worse by them. Timed once, three rounds, on an earlier build that also had parts of the sets below: camera-pipe 4.27x to 2.94x C, spectral-norm 2.26x to 1.93x, sat 2.05x to 1.61x, scene 0.73x to 0.74x.

## Second set: branch loops-land, eight commits and a FINDINGS note

**State at 05:00: not landed on its own. All nine commits are in the coordinator's branch agent/batch (there 3f531f69f to 1989c4cd2), whose one run of lints, tests and counts decides for them. Until that run is green, clippy, the tests and the counts have not been run on the final commits.** Earlier forms of the same changes passed the 1,309 tests of the machine, barb and x86-64 crates, and the numbers below are from those earlier forms. Look at primes first in the new counts: it should be back at 1.00.

| commit | gain, counted | lines outside tests |
|---|---|---|
| Fill lanes once for every equal constant of a batch | with the next: spectral-norm 0.932, matmul 0.997 | +10 -2 |
| Keep floats in vector registers across a batch of lanes | above | +114 -63 |
| Expand the arm a range decides at a function's only call | bilateral-grid 0.991 | +1 -5 |
| Compare two bits without a branch on either | sat 0.950 | +125 |
| Add a bit that a branch only counts | game-of-life 0.890 | about +110 |
| Read a count of bits in batches only as a sum | none; removes a second form | +10 -48 |
| Compare the upper bound of a clamped float as a float | histogram 0.947 | +62 |
| Hold an Int with small magnitudes as one signed word | records 0.891, camera-pipe 0.973, deltablue 1.004, matmul 1.002 | +175 -27 |

- Compile instructions, measured on eleven programs: 0.988 to 1.001.
- Outside the benchmarks, 189 sources built both ways: nine images differ, output the same. perft 0.997, twice. datetime's zones 1.022 and 6 KB larger, from the signed word.
- **The fault to know:** the first form of the count rule only read branches that answer a value, not arms that go on with a loop. The commit after it had removed the older form, so primes ran 1.50x, with every test green. The switches hid it too, as the removal had none. The commit now handles both, with a test, `adds_a_bit_that_a_loop_counts`.

## Not landed: branch loops-unlanded (on top of loops-land), one commit each, all compiled (`cargo check --tests`)

Each commit's message has its state and numbers.
1. **Choose a loaded number that is only compared with another** (choices.rs, 22 lines fewer). edit-distance 0.973, but cd 1.059, dijkstra 1.048, deltablue 1.017. Both arms run in place of a branch that may be mispredicted: only time can decide. Next: time those four and camera-pipe.
2. **Call a guarded definition only for its large arm** (barb/inline.rs, +71 -20). Changes no benchmark. Written for `F64.round_of_nat` in histogram's loop, which is still called; find why, or drop it.
3. **Carry the quotient of a counter's quotient** (counters/division.rs, +92 -12). bilateral-grid 1.017 in instructions for one division fewer an element. Time it.
4. **Write out longer rounds that change the places of what they carry** (unroll.rs, word_rotates.rs, +79 -18). For blake3, once `data`'s rows are in: its rounds count 178 instructions, about 114 with each rotate taken as one, which fits the limit. **An earlier form crashed the compiler:** `faun build` of programs/sha256/main.fn, and of blake3 with rows, panicked with "an arbitrary-precision integer has no fixed width" (model.rs), from `Shapes::join` in word_rotates.rs, since unrolling comes before naturals are given words. `Shapes::bits` now answers None for them. The new test, `rotates_no_number_without_a_width`, compiles and has not been run. Any commit before this one with the same subject (c6590c1ab, 5e136e802) has the crash.
5. **Work out once what every arm of a branch comes to** (new pass, arm_sums.rs, 399 lines). Adding two signed words asks both signs and has four equations, all of them `x + y`. An earlier 669-line form (loops-held, tested) gave, over the signed word alone: camera-pipe 0.754, records 0.856, matmul 0.98, but scene 1.017, gorilla 1.025, richards 1.011. This form reads no quotients and rewrites a branch only if that removes it. **Not run.** Without quotients an earlier build had camera-pipe at 0.81. The coordinator's bar: it must pay in several programs and replace existing rules; it is the largest gain known for camera-pipe.

Superseded, all mine: loops-next, loops-sums, loops-unroll, loops-grid, loops-rest, loops-rest2, loops-all, loops-was, loops-arms, loops-rounds. loops-held keeps the longer arm_sums.

## Where my programs stand, and what stops each

Counts are times C with the second set in. Times are older, as said.
- **camera-pipe, 3.28x** (time about 2.9x). Signs of Int sums (5 above) are a quarter. Then lists built for each pixel in `demosaic`, and `sharpened`: 27 reads a pixel, each with its bounds test, some 70 of 268 instructions (read off the listing). Testing the least and greatest index once and keeping the present loop for the edges would remove most.
- **conjugate-gradient, about 3.1x** (time 1.67x at the start). By samples at full size: the gathering loop took about 680 ms against C's 550, limited by the cache; building one growing list for each row took about 1,040 against 350, a third of it allocating and moving. That is lists and the runtime, not loops.
- **sat, 2.44x; histogram, 1.94x; bilateral-grid, 1.98x.** histogram: five float clamps a pixel, each two compares and branches where C has minsd and maxsd, and the call in 2. bilateral-grid: unbounded Int sums, and a sign that goes either way.
- **spectral-norm, 1.63x; fft, 1.28x; n-body, 1.48x; matmul, 1.97x (1.06x in time at the start).**
- **game-of-life and scene are not behind:** timed with the first set, five rounds, 0.61x and 0.70x C, for 2.85x and 2.82x the instructions. Do not choose work by their counts.
- nl-means and local-laplacian: 0.99x and 0.81x C by samples only; confirm.

## Ideas not started, best first (estimates are believed)

1. Bounds of a group of reads at fixed distances tested once, as under camera-pipe: about 8% of its instructions, also blur-like stencils. The slower copy of the loop costs image size.
2. Float `max` and `min` as one instruction: x86-64's maxsd(limit, x) answers x for a NaN, which is what `if limit > x then limit else x` does; check each operand order. Two of five instructions a clamp in histogram, local-laplacian and raytrace.
3. sha256 (1.24x): eight words change places each round. Unrolling by a factor, not whole, would remove 11 of 49 instructions.
4. Facts a branch says of a difference: `bytes.get(size - 4 + k)` under `size >= 4` still tests; the same in lz77's matching.

## Tried and failed

In eval/FINDINGS.md: choosing without a branch, carried quotients, guarded calls, agreement by table. Also: naming Int's operations in Barb was considered and not built, since ranges, evaluation and both storages would each need a rule for every operation.

## Tools, in handoff/tools/loops

- `prof.sh FAUN PROGRAM [LINES] [TAG]`: callgrind of a benchmark by function. Set FAUN_BENCHMARKS.
- `hot.py COUNTS IMAGE [MINPCT]`: its disassembly with a count on each instruction. The most useful one.
- `everywhere.py OLD NEW`: builds eval's and examples' programs both ways, counts those whose image differs, compares output. Set FAUN_REPO. zones and now print the time, so their output always differs.
- `long.py ROOT BASE`: functions over clippy's 40 lines in files changed since BASE.
- `switches.py`: how one build measured every change by itself. Give every change a switch, removals too.
