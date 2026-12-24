# calls: recursion, inlining, the calling convention, register allocation

Written 24 December, 05:00. "Counted" means instructions at the benchmarks' quick size under valgrind, against C or against the same branch without the change. "Compile" means instructions the compiler takes. Times are few and were taken on a busy machine: take them as rough. "Believed" is marked.

**Means here are over 80 programs, without binary-trees.** The compiler works that one out ahead of time, so it counts next to nothing and pulls the mean down: over all 81, which is what fb.py prints and what I quoted on the board, the last figure below reads 1.107 where it is 1.274.

## Landed on claude/magical-fermi-my52ah

23 December, five commits ending 601758f70, about +535 -121 lines:
- 567eea69d Start a loop with a value in a bank the loop reads it from.
- e88aebad4 Broadcast once before a vector loop that loads nothing to set up.
- 3c2353c28 Overwrite at a call only the registers its callee writes.
- e184942e9 Count what a loop keeps only where a bank may run short.
- 601758f70 Inline the conversions of an index into other crates.

Counted: mean 1.304 to 1.301 times C (1.133 to 1.130 with binary-trees); scene 0.950, cd 0.974, histogram 0.978, word-frequency 0.979; worst support-ticket 1.004. Compile: cd +0.5%, json, lz77, scene, interpreter and dead-links about 1% less.

## Waiting to land: branch calls-land (6720a72ec), five commits and two FINDINGS notes on aa25a1067

**State at 05:10: not landed. It is in the coordinator's agent/batch, which gets one test run with the other agents' work and lands as a whole.** My own run was stopped for that. It had built 6720a72ec for release; its clippy had not finished and its tests had not begun. Below calls-land in the batch are the runtime's maps and the read rule, so the recorded x86-64 sizes will probably move again.

| commit | gain, counted | lines, tests included |
|---|---|---|
| 48640bbc3 Follow a number past the block that tests it to every side | timers 0.917, parser-combinators 0.954, concordance 0.975, datalog 0.987; regex-nfa 1.020, baskets 1.013, local-laplacian 1.010 | +207 -82 |
| 143a347c3 Reserve room for a counted loop that reads its list | lz77 0.879 | +111 -23 |
| d39aef892 Take a branch that leaves where an earlier one decided it | lz77 0.836; compile json +1.0%, lz77 +1.4% | +286 -90 |
| 5395329a4 Carry a running total over the links of a chain | no benchmark; a sum over a user's linked type takes no stack for each link | +35 -20 |
| 3c16fc55c, b14152719, 6720a72ec | FINDINGS notes on three things not worth building | +22 |

Checked, with a compiler whose code is that of 3c16fc55c (the commits since change only tests and notes):
- All 81 against aa25a1067: mean 1.282 to 1.274 times C (1.113 to 1.107 with binary-trees), every output right, lz77 0.726. Worst: regex-nfa 1.020, baskets 1.013, local-laplacian 1.010.
- Every .fn file built both ways: 371 programs, 342 images changed, since the shared allocator's code changed. None fails to build with one only. Worst +0.7%, a constant of some 800 instructions in small probes; best eval/probes/match 0.479, eval/workloads/png 0.936. Two outputs differ, and both programs also differ from themselves: datetime's zones prints the time, random's deal draws at random. Four run past 40 seconds with both and were not compared.
- Clippy clean and 3,195 tests, 4 failed: `passes_standard_library_expectations` on the 6502, known and not from here, and three expectations of mine. Those are corrected and type-checked, **not yet run**:
  - `ladder_code_size_ratchets` and `matches_recorded_image_sizes` (x86-64): dumped and compared, each program's own instructions are the same; the shared allocator changed length and moved the padding of aligned loops. They will probably move again in the batch: the next section says how to judge that.
  - `nested_reservation_requires_a_stable_inner_count`: my new case expected one reservation for all rows where the pass makes one for each.

## A recorded size moved: harmless, or real?

`ladder_code_size_ratchets` subtracts the size of one program from that of each other. Every program contains the same allocator and list routines, and loops are aligned, so a routine that grows by three bytes moves the padding of all that follows. The number of one program can then change though its own code did not, and the program subtracted can change too.
1. In a clean checkout, `tools/calls/dump_ladder.sh crates/targets/x86-64/src/linux/tests.rs OUT` writes the bytes the test measures, one file a program, in the test's order (00 is the program subtracted). Do it with the change, then with the source files of the change put back to their old text, into another folder.
2. `compare_code.py OLD NEW` gives for each program its bytes, what each opcode gained with padding apart, and whether its own instructions, those beyond program 00, are the same.
3. **Harmless:** "the same" for every program, and the gain is padding and longer jumps. Record the new number and say so in the commit. Mine: "a shared intermediate" went 7 to 32, of which 23 were padding and 2 jumps.
4. **Real, or not known yet:** "CHANGED, look". It can still be only another choice of register, so read `objdump` of both. More instructions, a load, a store or a call that was not there is a loss to fix, not a number to update. If program 00 itself grew, the shared routines grew: look at them once, for all.
5. `matches_recorded_image_sizes` records the programs of this ladder less "reading the count" (SIZES in crates/machine/tests/support/backend.rs). Add that one back before comparing: mine went 6192 to 6200, so most entries fell by 8 while their images stayed as large. "the count" rose 8 to 24, by padding.
compare_code.py was checked on the code of images built by two compilers. dump_ladder.sh is what I ran on 24 December with its paths made arguments; in that form it was not run.

## Not landed: branch agent/calls-recursion (8c90124c5), one commit on calls-land

"WIP: Write a recursion that branches into itself" (crates/barb/src/leaves.rs, +433 -103 with tests). A recursive call whose result is used on is replaced by the whole definition, some levels deep. **It type-checks. In this form it has not been built for release, run, tested or counted.** Its limits: a recursion on numbers up to a cost of 2048 (MOST_UNFOLDED); one on values held in memory only if it calls itself once a round besides its loop, up to 256.

Counted with an earlier build that took the limits by hand:

| program | run | compile |
|---|---|---|
| fibonacci, limit 1024 / 2048 / 4096 | 1.29x C to 0.97 / 0.90 / 0.87 | 114M to 123 / 136 / 161M |
| regex-nfa, one level | 1.25x C to 1.10 | 223M to 242M |
| merge-sort, sorted-map | +4.6%, +1.7% | |
| rbtree, binary-search-tree, expression-problem | -0.8%, -1%, -0.6% | +9% to +11% |
| interpreter, only at limit 1024 | -8.6% | +54% |

Hence the rule: numbers yes, held values almost never. fibonacci timed, once each: 2.53x C before, 1.55x at limit 1024, 1.36x at 2048. It is the only program known to gain much, regex-nfa second, so weigh 330 lines against that.

Next: count all, build every program both ways, then these tests, which failed in an earlier form that unfolded far more (many should pass now, believed):
- Take as real losses until shown otherwise: `checked_lengths::checks_fused_range_length_once`, `barb_recognition::only_whole_child_lists_can_use_the_header_length`, `report::reports_a_tree_that_cannot_use_a_region`, `report::reports_current_value_and_object_forms`, `regions::choosing_the_constructor_after_the_children_needs_no_region`, `construction::list_returned_is_not_copied`. The expansion should decline where a later step knows the recursion.
- `placement::recursion_returning_a_record_uses_no_memory` and its tagged twin: still no allocation, 500 calls for 700. An expectation to update, with that reason.
- `nests` in leaves.rs may not be needed any more: delete it if no count changes.

## Not started: read a list's length as its end less its start

`Role::Left` in crates/machine/src/ir/counters.rs already drops a count down beside a count up and tests `start == end`. For a list being walked it declines for three reasons, read in the code:
1. `only_tested`: the length is also read on the way out (merge-sort's `cut`, csv-stats' `parse_digits`). Read it there as `end - start`.
2. `stepped`: some round leaves both alone (merge-sort's `merge` moves on in one of two lists). The sum still holds.
3. `stepped` wants `uses[next] == 1`, and two rounds may hand on one step. Checked in the listing: this is what stops sudoku's loop over the digits.

At most: merge-sort 3.2%, csv-stats 1.4%, sudoku 1.2%. Nothing for reverse-complement, and towers is a recursion. It must decline where a repeated path reads the length for something else. The coordinator's terms: 1 and 2 first, 3 for sudoku after; keep it if two programs gain 1% and none loses, in under about 100 lines; after the merge of main.

## Where my programs stand, and what stops each

Counts in times C with calls-land in; times in brackets, from the same code, five rounds on a busy machine.
- **towers, 3.3x (no time).** Three piles of three words and a count pass through a block in memory: 35 of 96 instructions a call move it. Neither shorter form of a list helps, since every pile is written. Piles that all end at their buffer's capacity would need two words, by hand count 3.0x; nothing proves that today. Chains gave 2.1x and were dropped: FINDINGS says why.
- **fibonacci, 1.29x (2.5x):** the branch above.
- **lz77, 1.7x in time.** The match copy checks its distance each round, `at - distance` against zero and the length: 6 of 9 instructions, 3.2% each. Next lead.
- **regex-nfa, 1.27x (1.55x):** `add` is half of it; a list allocated for each byte read is about 15%.
- **fannkuch-redux, 2.2x (1.38x):** near what it can be with 8-byte elements; mispredicted branches (believed).
- **n-body (1.24x):** needs two floats worked on at once in straight code; that is loops' area.
- **sudoku, 1.74x (1.19x):** 15-20% copies the board for each try, 5% works out for each digit what depends only on the cell.
- **raytrace, 1.95x (1.12x):** a three-way comparison of two floats takes about 10 of 50 instructions. **nqueens, 0.89x (1.11x):** not looked into further.

## Ideas, best first (gains believed unless said)

1. The match copy in lz77, above: the range facts to drop both checks may be data's solver's.
2. Needless `and` masks: 1.1% on average, 4-6% in records, timers, sorted-map and expression-problem (counted as instructions, not all removable).
3. Constants of 64 bits made again in each round of a loop (`movabs`): csv-stats, hashmap.
4. Spills are 13-24% of scene, rbtree, sat, datalog, lru, cd and richards (counted). The per-callee clobbers took a part.
5. The release profile of the compiler sets neither thin LTO nor one codegen unit: a cheap try for compile speed, never measured.
6. thread.rs repeats its rounds until nothing changes; this is where json's and lz77's extra compile time goes.

## Tried and dropped, not all in FINDINGS

- Unfolding a walk that rebuilds its type, or that enters a large loop: scene +86%, sudoku twice as much.
- Deeper unfolding of a recursion that calls itself once: nothing. Hoisting with a lower worth (5): no change.

## Branches

- Keep: calls-land (agent/calls is the same commit), agent/calls-recursion.
- calls-chains (36ea1b6c8): the dropped chains, tested only by counts, kept as a record.
- Superseded: agent/calls-next, calls-next-old, calls-old, calls-built, calls-settled, and the tag calls-exp (the recursion with its limits read from the environment).

## Tools, in tools/calls/

Each needs valgrind and a checkout of the benchmarks (BENCH, default /home/user/benchmarks) and writes under WORK (default /tmp/faun-work). All but dump_ladder.sh were run after being copied there.
- **both_ways.py OLD NEW [DIR...]**: every .fn file built with two compilers; where the image changed, output and instructions compared, worst first. Worth using for every landing. It found a 2.8x loss that the 81 did not show.
- cg.py FAUN TAG [PROGRAM...], then hot.py X.sym X.cg -m PERCENT: a listing with how often each instruction ran.
- cc.sh PROGRAM FAUN...: instructions each compiler takes.
- dump_ladder.sh and compare_code.py: see "A recorded size moved".
- views.py FAUN TAG and ends.py TAG: the counts behind the note on list words and the pairs above. They read cg.py's files; views.py reads the text of `faun emit machine` and breaks if that changes.
