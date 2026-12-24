# Handoff: making Faun faster, 24 December

Start here, then read the note of the area you take up. Everything on this branch is notes and scripts: merge nothing from it, and delete it when the work is done.

## Goal
Improve the compiler against faun-lang/benchmarks in compile time, memory and run time. The biggest gaps first, by general means that do less work and use what Faun's semantics allow. Fewer, simpler passes with clear interfaces. No tuning of code alignment, and never a rule that knows a benchmark. Target: 0.9x C in time, read as a mean of at most 0.90x without binary-trees (it is computed ahead of time), and no program slower than 1.11x.

## Decided by the user
- Rebinding: "`x = f(x)` gives a name its next value, in its own block. Anything else needs a new name." A full ban, and a version that looks at later reads, were turned down: the rule is to be simple, with no edge cases.
- Arithmetic between plain numbers must be exact in its type, or it is a compile error. It follows names, local ones too: a name bound directly to a number, or to such arithmetic, counts as that number, so `n = 3` and then `n - 5` at a `Nat` is an error. What depends on a parameter or on input is as before. claude/wip-exact-numbers does not follow local names yet.
- `Nat` subtraction that stops at zero stays, as a known gotcha.
- The warts note lands once both rules are in, brought up to date (names.md says how).
- Endless loops: the contract is in docs/language/computation.md; contract-cases/ has the programs that test it (merge.md says what each must do).
- No care for backward compatibility: early development.
- No pull request until the user asks for one.

## Branches (faun-lang/faun; none is to be merged without its tests)
| branch | what it is | note |
|---|---|---|
| claude/magical-fermi-my52ah | our work, landed and tested | |
| claude/wip-batch | all ready work of six agents on top of it, one test run to pass | |
| claude/wip-merge-main | everything: main, our branch and wip-batch, merged; start here | merge.md |
| claude/wip-exact-numbers | the rule for arithmetic between numbers | names.md |
| claude/wip-warts | known warts of the language | names.md |
| claude/wip-rows | short lists stored as their elements: richards -17% time; camera-pipe compiles 1.64x | data.md |
| claude/wip-allocator | go on from where the last search ended; for concordance; never built | runtime.md |
| claude/wip-shift-bound | `x >> 8` keeps its range: 6502 products 2.2x fewer cycles | runtime.md |
| claude/wip-loops | five more changes to loops, one commit each | loops.md |
| claude/wip-recursion | a recursion that branches, written into itself | calls.md |
| claude/wip-passes-small | four small safe commits, not tested | passes.md |
| claude/wip-passes-merge | five analyses merged into two, about 525 lines fewer; right output, 1.13x the instructions | passes.md |
| claude/wip-loops-held, -chains, -6502-product, -passes-keeps | kept as records or ideas | the same notes |

In faun-lang/benchmarks: claude/magical-fermi-my52ah, and claude/wip-names, whose renames go onto main's programs by script (names.md).

## How to work, from what went wrong
- **Time decides.** Instructions misled us: richards took 5% more and 17% less time; concordance is 1.13x C in instructions and 1.78x in time. Use counts for small changes and to catch losses.
- **Green tests do not show speed.** A build that ran concordance with 133x the instructions passed every test run on it, and primes once ran 1.5x. Before landing: full tests on the very tree, counts over the 81, and every program built both ways (tools/calls/both_ways.py), since the 81 missed a 2.8x loss in a probe.
- **Land in batches.** Six branches with a full run each blocked everything for four hours. Combine what is ready, run once.
- **Merge main often.** We fell 191 commits behind.
- **Never build two checkouts into one target directory.**
- **Counting needs the middle input size,** which main dropped from the benchmarks: tools/shared/quick.json keeps it, and fb.py there reads it. Set FAUN_BENCHMARKS to the checkout and FB_WORK to a folder for builds, and GCC in the script to a gcc 16. Other scripts in tools/ may still carry paths of the old session.
- **Say which programs a mean covers.** Binary-trees is computed ahead of time and flatters a mean: with it our branch is at 1.113x C in instructions, without it at 1.282x (both at quick size, at aa25a1067). Means in the notes near 1.11 to 1.13 have it in them. tools/shared/fb.py leaves it out since the last day.
- Four or five agents at once, a build queue (tools/shared/heavy), and set times when everything stops for a timing run.

## First: measure, before any agent starts
The user asked for this order: time what has been done so far, find out which changes really help, and only then start agents on more. Until now almost everything was judged by instruction counts, on a shared machine without hardware counters.

1. **Prepare the machine.** Write down processor, cores, memory and kernel. Fix the clock if you may (performance governor, no turbo), keep one or two cores for timing (`taskset`), and check that `perf stat` gives cycles, instructions, branch misses and cache misses. Time one compiler against itself first: the spread between two equal builds is the smallest difference that you may believe.
2. **Time all 81 programs, with nothing else running:** C, 290ea64 (where we began), and our branch now. Report the mean without binary-trees, and every program over 1.11x C.
3. **Then the steps between,** to see what each group of changes gave in time:

| compiler at | what it added | by instructions |
|---|---|---|
| 290ea64 | the start | 1 |
| 601758f70 | register allocation, and what came before it | 0.973 over 80 programs |
| dad465d0b | first loops set, slot clearing deleted | spectral-norm 0.485, fft 0.887 |
| 68c6e9929 | compile time; images identical | |
| aa25a1067 | sizes, endless loops, solver bounds | |
| claude/wip-batch, in its parts | names (no change), maps and 6502, read rule, calls, second loops set, exact patterns | each area's note |

4. **Time the branches that only time can judge:** wip-rows (richards, blake3, camera-pipe), and in wip-loops the choice without a branch (edit-distance, cd, dijkstra) and the carried quotient (bilateral-grid).
5. **Weigh run time against compile time, change by change.** The user does not want the compiler to get much slower. For each group of changes, and for each single commit that costs compile time, give in one row: time run (mean, best, worst program), time to compile (the same; wall time from a cold start, and instructions), peak memory of the compiler, image size, lines added. Then recommend keep, make cheaper, or take out:
   - Little or no gain in time: take it out if it costs compile time or much code.
   - A gain in a few programs, paid for by all: look for the cost first. It is often one analysis run too often, or code written out for every type.
   - Compile time as a whole has a head start to protect: by instructions the landed work compiles in 0.728x of what 290ea64 took. Say what each candidate would take back from that.
   Known cases: the faster maps (baskets +12.7% to compile, mean +1.0%; datalog 1.40x to 1.22x C in one rough timing), rows (camera-pipe 1.64x to compile, richards -17% time), calls' branch commit (lz77 +1.4%, json +1.0% to compile, lz77 -16% instructions), the recursion change (red-black tree +10% to compile, fibonacci -25%).
   The branch is also some 2,000 lines above where it began, and the user likes lines removed.
6. **Show the user the table and a plan, and wait for their word before starting agents.**

## Later: agents and timing on one machine
- Everything that uses a processor for more than a few seconds goes through one queue (tools/shared/heavy): builds, tests, counts, profiles. Here agents ran counts beside the queue, so the machine was never quiet.
- **A timing window is announced, then waited for.** The coordinator closes the queue to new jobs, lets the running ones end, checks that the load is near zero, times, and opens it again. `fb.py time` took the slots one by one instead, held the first idle while it waited for the second, and stopped everyone: do not copy that.
- Agents do not time by themselves. They ask, with two compilers and a list of programs, and the coordinator gathers the requests into the next window.
- Between windows agents use counts, simulated cache misses, and images.

## State when we stopped
The user chose to move before everything was tested, so the new session tests first.

- **claude/magical-fermi-my52ah (aa25a1067)** is what landed. Its only known failure is faun-mos6502 `passes_standard_library_expectations`, fixed in wip-batch.
- **claude/wip-batch (5644d0955)**, 32 commits on it. Parts tested alone: maps and 6502 (all 3,423 tests and clippy); names (3,419 of 3,423: the 6502 failure, and three from one word in a test, since fixed). Not tested: the read rule, calls' five, loops' eight and exact patterns in their final form, and all of it together. Clippy finds four small style errors: barb optimization_tests.rs:1542, machine optimize_tests.rs:2529, x86-64 encode.rs:1554 and machine.rs:796; the crates that depend on those were not linted. Recorded image sizes will probably need correcting: calls.md says how to tell a harmless change. Counted as a whole (results/counts-batch.txt): 0.984 of what landed, 1.282x to 1.260x C in instructions without binary-trees; lz77 0.726, game-of-life 0.890, records 0.892; worst baskets 1.021 and regex-nfa 1.020; primes unchanged; every output right. Peak memory of five programs is in results/memory-batch.txt.
- **Decide on the maps' commit** (25d9602ff in wip-batch, "Find a map's place by the digest's high bits"). It makes programs with maps slower to compile: baskets 1.127, dead-links 1.100, datalog 1.075, lru 1.069, group-by 1.058 in compile instructions; mean 1.0096 over the 55 programs counted, cause unknown. In one rough timing it took datalog from 1.40x to 1.22x C and k-nucleotide from 1.16x to 1.03x. Time it both ways, look for the cause (more code for each map?), then keep it, repair it or take it out.
- **claude/wip-merge-main** (faun 863166b5c, benchmarks d3a1c45) is main (fa2855083, bfd0de9) merged with wip-batch and its renames. It is meant to become the working branch, which can fast-forward to it in both repositories. Checked: it compiles with its tests, one release build, the 18 contract programs, right output of all 81 at check size, `faun test` of the library. Counted (results/counts-merge.txt): 1.331x C with main's compiler, 1.260x merged, 0.947 of main, and the same as wip-batch on every program, so main's narrower proof that a loop ends costs the benchmarks nothing. Best: spectral-norm 0.451, dead-links 0.538, timers 0.561, sorted-map 0.644. Worst: conjugate-gradient 1.031, local-laplacian 1.024, graph 1.020. Not run: clippy, the Rust tests. merge.md lists what to run, in order.
- **Failures to expect**, seen in wip-batch's test run (707 of 3,445 tests run when this was written): `carried_folds::keeps_lines_with_another_use` and `keeps_slices_of_the_lines` hold Faun that does not compile ("this splice cannot contain a string"): bind the text before the splice. `carried_folds::folds_lines_as_they_are_read` still finds the lines built in one of its programs: a real question, though error-handling and parser-combinators do keep their gain in memory on that build. `signed_families::a_small_signed_number_is_a_sign_and_a_word_beside_a_large_one` and `float_order::shared_float_clamps_read_patterns_only_where_one_test_decides` state the code of before the second loops set ("Hold an Int with small magnitudes as one signed word", "Compare the upper bound of a clamped float as a float"): see whether the new code is what those commits mean, then correct them.
- **Order for the new session:** (1) clippy and all tests on wip-merge-main, and repair what they find; (2) move the working branches to it, by fast-forward; (3) merge what main has gained since; (4) measure, as above; for the step table use the older commits as they are; (5) report to the user, and wait.
- `<<` between plain numbers that loses bits: the plan is to make it an error under the numeral rule. The user was told and had not objected. `/ 0` stays defined.
