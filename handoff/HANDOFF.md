# Handoff: making Faun faster, the evening of 24 December

Everything on this branch is notes and tools: merge nothing from it, and delete it when the work is done. It follows the notes on `claude/wip-handoff`, which still hold for the areas they cover.

## Goal
Improve the compiler against faun-lang/benchmarks in compile time, memory and run time, by general means. Without binary-trees, a mean of at most 0.90 of C's time and no program over 1.11. The compiler should not get much slower, and lines removed are welcome. Never a rule that knows a benchmark, and no tuning of code alignment.

## Where it stands
All finished work is on main, up to db52411 (pull request 827). The published run of that commit, all 81 programs in 8 languages, is `results/2026-12-24-223023.json` in the benchmarks repository.

- Faun takes 0.94 of C's time in the mean, where the run before had 1.03.
- Faun takes 1.09 times C's memory, as before (1.08). The mean is of the 46 programs in which C holds 10 MB or more. Half are at or below C, and a few are far above: csv-stats 10.3 times (670 MB against 65), group-by 3.8, reverse-complement 3.3 and conjugate-gradient 2.2. Without the first three the mean is 0.98. Nobody has looked into why yet.
- 22 programs are over 1.11 times C, where 30 were.
- Compiling takes about two thirds of the instructions it did before this work.

The furthest behind, as multiples of C's time:

| program | now | the run before |
|---|---|---|
| richards | 5.04 | 4.59 |
| towers | 2.18 | 2.04 |
| blake3 | 2.06 | 2.76 |
| conjugate-gradient | 1.96 | 2.22 |
| camera-pipe | 1.73 | 2.62 |
| k-nucleotide | 1.63 | 1.42 |
| sat | 1.41 | 1.54 |
| fibonacci | 1.38 | 2.68 |
| lz77 | 1.34 | 1.42 |
| reconcile | 1.33 | 1.40 |

## What to do next, in order
1. **Finish short lists: `claude/wip-agent-lists-3`, not to be merged as it is.** A list whose one short length is known is held as its elements, with no allocation. An earlier version took blake3 to 0.51 of its time, camera-pipe to 0.89 and richards to 0.95. Four tests fail:
   - `ported_programs_pass` and `probes_match_the_interpreter` run out of the interpreter's fuel. This may be a real fault, and its cause is not known. The first is at `civil.fn:904` of the datetime library.
   - `short_list_read_at_a_place_found_at_run_time_is_not_built` and `builds_constant_table_once_outside_loop` expect a shape that changed.

   It adds about 1,290 lines, and 1.4% to compiling in the mean but 38% for blake3. The fuzzer and the console tests have not run on it.
2. **Its commit 2450f7f41 could land alone.** It keeps what fits of a large 6502 frame in the zero page. The whole branch takes richards on the 6502 from 1,280 to 814 million cycles, but the commit was never measured or fully tested by itself.
3. **Find what slowed k-nucleotide and towers before this work.** Their programs changed only in formatting since the run at 516e45a. Built from today's sources, the compiler from before our work gives 2.07 and 2.28 times C, and main now 1.63 and 2.18, against 1.42 and 2.04 at 516e45a. So the loss came in between 516e45a and pull request 811.
4. **richards.** Its record is split into 7 registers and packed again (about 32% of the time), its queues are copied (about 8%), and claims are taken early (about 9%, an estimate). Keeping a record of a word's size as one word builds on short lists.
5. **Let a loop leave with a buffer it borrows.** Only a design, in the message of the empty commit on `claude/wip-agent-memory-5`. Stop if it is under 1.5% on shapes, support-ticket, access-log and error-handling.
6. **Count the tiny allocations** of each benchmark, by the length of the list. It tells whether keeping short lists inside their handle, with the length known only as the program runs, would be worth a larger handle and a test at each read.
7. **The peak memory of csv-stats, group-by and reverse-complement.** These three alone lift the mean from 0.98 to 1.09.
8. **sat** has not been looked into.
9. **Walks over short constant lists written out** took 16% off raytrace's instructions and about 10% off parser-combinators', but cost shapes 9%, and an earlier trial nearly doubled raytrace's compile. It needs a rule that leaves text alone.

Published binaries could be built with fat LTO and one codegen unit in release.yml, which made the compiler itself take 7% fewer instructions.

## Old faults, still open
The programs are in `bugs/`. All four fail the same way on the compiler from before this work.

- `hang.fn`: the built program never ends. The interpreter stops with "attempt to multiply with overflow" or a call that breaks Barb's facts. **Start here: it is the one that a user could meet.**
- `facts-from-end.fn`: the interpreter finds `fold_back.from_end` passed a length above the bound it holds, by one. The built program is right.
- `narrow-word.fn`: the interpreter at 32 bits stops with `DoesNotFit`, for any argument but 0. The other targets are right.
- `live-optimizer-off.fn`: a heap block is left at the end, only with Barb's schedule skipped.
- Also seed 12001726 of the fuzzer built at 890ec6459: a program is refused for the 6502 because it "shifts by a known distance only". The seed gives that program only with that build.

## What this round taught
- **Time decides.** k-nucleotide runs 17% fewer instructions than at the run before and takes 15% longer.
- **Build the fuzzer from the head you test.** Its interpreter runs the compiler built into it and not the one that `--faun` names. A stale one hid a fault.
- **Fuzz twice.** The second ten minutes, with new seeds, found faults that the first had not.
- **To learn a fault's age,** use `tools/agetest.py`: it adds a test to `src/fuzz/src/reference.rs` which runs every program of a folder through each interpreter. Check out the old commit, run it, and throw the change away.
- **A `.out` file in `src/cli/tests/found` starts with the program's argument,** and what it must print follows.
- **The site leaves programs out of its means,** so quote what `tools/standing.py` gives. A language's mean leaves out what it runs 20 times faster or slower than every other, and the mean of memory leaves out programs in which C holds under 10 MB.

## Tools
Put `tools/` in a folder of its own with `bin`, `gate`, `logs`, `results` and `ir` beside the scripts. The scripts expect the worktrees `/vault/repos/.worktrees/faun/merge-main` and `/vault/repos/.worktrees/benchmarks/timing`: change these for another machine. Compilers go in `bin/faun-NAME`.

- `in COMMAND`: the tools for building and testing Faun, from `env/`.
- `heavy COMMAND`: queues builds and tests, at most four at once, and none while timing. `quietly COMMAND`: runs one thing alone.
- `changed.py OLD NEW`: which benchmarks build differently, and by how much their counts moved. The quick first check.
- `runs.py`, `counts.py`: every benchmark's run, and its compile.
- `time.sh NAME "COMPILERS" PROGRAMS`, then `analyse.py results/NAME.json`: times compilers against C.
- `land.sh NAME OLD SEED`: builds, tests, pushes over the hash OLD, and fuzzes for ten minutes.
- `hot.py COMPILER PROGRAM`: the hottest machine code.

The full run for the site: in the benchmarks repository, `nix flake update faun`, `just test`, and then `python3 bench.py run --afresh` with nothing else running. It took an hour on a Ryzen 9 9950X.
