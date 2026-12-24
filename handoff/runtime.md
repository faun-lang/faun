# runtime: the standard library, the allocator, host input and output

`$S` below is the old session's scratch directory. It held the scripts, timings and compilers named here;
what is worth keeping is in `tools/runtime`. "Checked" means I measured or ran it; "believed" means I did not.

## Landed
All counts are instructions on x86-64 at the benchmarks' quick size, new over old, unless they say otherwise.

- `07ccc4ccd`..`9cb6959b3`, 7 commits, +147/-242 lines. Checked by counts; no trustworthy times exist.
  - `07ccc4ccd` A sorted map is walked once to change or insert an entry. With the rest: timers 0.612, sorted-map 0.646.
  - `edaac2f3b` and `9cb6959b3` Text is hashed eight bytes at a time, and a hash ends in a product. dead-links 0.599.
  - `ca09fbbce` Printed lines are written as they fill a buffer. reverse-complement 0.975, peak 341 to 316 MB.
  - `54b6e16a7` Input is read into an ordinary buffer (+7/-123 lines).
  - `85d33d6f0` A list grows by what is copied, not by what it holds. Peaks: conjugate-gradient 304 to 277 MB, group-by 761
    to 706. It costs instructions: cd 1.051, lru 1.040, datalog 1.032, conjugate-gradient 1.028, graph and save-load 1.020.
  - `15f6630a5` FINISHING goes from 64M to 96M.
- `a7248c92b` Recorded sizes that the growth changed.

## Ready: agent/runtime-maps, `f7c97549b` (5 commits, in agent/batch under other ids)
Checked at this commit: clippy clean on every crate, 3,423 of 3,423 tests pass (21 are marked to skip). The batch as a whole is the coordinator's run.
- Wide products come from one routine where code is scarce (the 6502): two in a program take 6,849 bytes and not 9,115.
- A hash's shifts are all tested on the host, and a few on each target.
- A definition is charged only for the folding that gives no value; the pass still pays for all, up to 8M. 742 images the
  same, 4 smaller (perft by up to 9.5 KB), none larger. Compile instructions over the 81: mean 1.00105, worst crc32 1.0083.
- A map's place is the high bits of the digest, which its index holds, so growing it hashes no key again. Over the 81 the
  mean against C goes from 1.113 to 1.109 in instructions: dead-links 0.910, cd 0.951, reconcile 0.954, lru 0.973; worst
  baskets 1.006 and savings 1.003. In one timing of 9 runs datalog went from 1.40x to 1.22x and k-nucleotide from 1.16x to
  1.03x. datalog's peak rises from 152 to 178 MB (C 224).
  Without binary-trees, which flatters every mean, it goes from 1.281 to 1.277.
  **It makes programs with maps slower to compile, and nobody has looked at why.** Counted on 55 of the 81 programs:
  mean 1.0096, and 8 over 1.01, worst baskets 1.127, dead-links 1.100, datalog 1.075, lru 1.069. The other 26 were not measured.
  Look at how much of `std/map.fn` is now inlined at each use, and whether its closed calls fold more. This is a guess.

## Not landed, in the order to take them

### agent/runtime-heap (pushed as claude/wip-allocator), `e8d94e7cb`: go on from where the search for a free block was
State: one commit on the maps branch. It type-checks with its test. **Never built, run or measured.**
- Why: concordance took 1.78x C's time (331 ms to 186, checked with split.py on `9cb6959b3`), but 1.13x its instructions.
  `nat.search` walks the headers of blocks in use, which are cache misses: 16 to 18% of the time.
- What: a freed block takes the start of the search back to itself. The next request it cannot hold walks again over all
  that the search had passed. The heap now keeps a third word, how far the search had got, and such a request goes on there.
- Next: build; run faun-machine's tests; compare concordance and conjugate-gradient by time (`ab.py`) and by peak.
  Count instructions with large blocks freed in both orders, and look at fragmentation in one long run.
- Keep it only if concordance gains time and conjugate-gradient's peak does not rise. Two others failed on that peak:
  nine size bins (concordance 1.54x to between 1.08x and 1.20x, peak 277 to 323 MB, save-load 1.38x to 1.58x), and taking
  the freed block first (concordance 1.78x to 1.33x, conjugate-gradient 1.66x to 1.50x, peak 277 to 324 MB).
- What may be wrong: a block between the start and the furthest place may have been freed since. The search goes round to
  it later, so I believe memory use rises little, but that is what the peak has to show.

### agent/runtime-halves (pushed as claude/wip-shift-bound), `fabc93da3`: bound what a shift down leaves
State: four commits on the maps branch. They type-check. **Not built in this form.** An earlier form, without the first
commit, was built: 1335 of 1337 tests passed, and the two that failed hold recorded sizes that shrank ("reading the count":
wasm 4688 to 4666, x86-64 6192 to 6088). Record those again.
- What: a word moved down eight places fits a byte, and its class now says so (`simplify/arithmetic.rs`). Then: nothing is
  below zero (`simplify.rs`). First: the 6502 asks the shared `conversions_taking_nothing` instead of its own weaker
  `fits_on_path`, which is deleted.
- Checked on the earlier form:
  - x86-64: no speed. 1.000 over the 81 programs and over 176 evals and examples whose image changed. All 255 images
    shrink, by 0.6% in all.
  - 6502: two 64-bit products in a program, 11.65M to 5.31M cycles; 200 products in a loop, 3.88M to 1.78M.
    87 images smaller and 109 larger (by up to 634 bytes), 4,091,230 to 4,057,780 bytes in all. datalog now fits.
  - wasm: 245 images smaller, 8 larger.
  - Compile instructions, on 5 programs only: raytrace +0.08%, csv-stats +0.18%, the others within 0.03%.
- Believed: the first commit undoes most of the growth on the 6502, which came from copying a number for a conversion that
  takes nothing off. Say how many still grow, and by how much.
- Next: build, test all crates, `grew.py`, `counts.py` over the 81, land. The last commit is only notes for FINDINGS.

### agent/runtime-wide (pushed as claude/wip-6502-product), `65dc51672`: rejected
The 6502's own 64-bit product. About 120 lines added and 32 removed outside tests, and little faster than what the shift
bound leaves. Type-checks, never built. It sits on an older form of agent/runtime-halves. Kept only for reference;
the timed assembly is in `tools/runtime/product6502` (98 bytes and 8,081 cycles, or 387 bytes and 3,596).

### Superseded
agent/runtime, agent/runtime-product, agent/runtime-budget and agent/runtime-sizes: all of their work is landed or
rejected. agent/runtime's last commit, "WIP half budget", is the rejected budget rule in FINDINGS.

## What stops each program
Times are from before the maps, on a loaded machine, so read them as rough. C's user and system ms, then ours, at full size.

| program | C | ours | what is left |
|---|---|---|---|
| concordance | 186 in all | 331 in all | the heap's search, above |
| group-by | 337+67 | 476+132 | records of 56 bytes copied into two groupings, their two strings counted each time; `nat.allocate` 11%, most of it one store to fresh memory; `seq.give` 8% |
| reverse-complement | 119+36 | 160+84 | the whole input is held (about 100 MB), so system time; `seq.move` 15% |
| reconcile | 409+68 | 652+20 | cache misses on a map's index and slots |
| access-log | 292+40 | 424+48 | `split` by a fixed pattern about 14%, 3 lists a line; comparing strings 17%, a cache miss on the stored key |
| save-load | 676+8 | 731+8 | about 1.08x: done, unless a quiet machine says otherwise |
| csv-stats | 508+28 | 514+108 | user time is level; one cache miss on each row's buffer is 38.5% of it; system time is memory held |
| gorilla, varint | | | arithmetic in the program: spills, and Int's sign compared at each step. Not the library |
| datalog, k-nucleotide | | | 1.22x and 1.03x with the maps, in one timing of 9 runs |
| timers | | | between 1.02x and 1.2x, too noisy to say |

## Not started, best first
1. **Lists stored inline or without a start and capacity**, for rows, short strings and the pieces of a split. It is the
   one change that touches access-log, csv-stats, group-by and reverse-complement (a 24-byte slice a line there, 94 MB in
   all). It belongs with data's work on layouts. I have no estimate of the gain that I measured.
2. **Split by a fixed pattern without a list of the pieces** where the program matches them at once: up to 14% of
   access-log. `data` has the evidence.
3. **Move a record into its last owner instead of counting it** when it goes into two groupings: group-by, up to the 8% in
   `seq.give`. Believed.
4. **Read and let go of input a chunk at a time** in programs that keep only parts of it. Tried by copying map keys out of
   the chunk: no gain in the two programs tried (FINDINGS). It needs a program that keeps little.

## Traps
- Instructions hide what the allocator and maps do. Judge both by time. `hot.py` samples time; callgrind cannot show a miss.
- The 6502 test of the library holds the whole library in 64 KiB. With the maps it has 1.9 KB left. A larger library or
  weaker folding fails `passes_standard_library_expectations`. I landed `9cb6959b3` without that test and broke it.
- eval/probes/closed-inline, closed-helper and closed-constant cost 13.7% more with the maps. Checked: it is the keys
  chosen. With nine other multipliers in the probe, new over old runs from 0.891 to 1.057.
- Never let two checkouts share a target directory: cargo took one checkout's crate for another's.
- `cargo clippy` stops at the first crate that fails; add `--keep-going` to see all.

## Scripts (tools/runtime)
Set `S` to a scratch directory, `FAUN_CHECKOUT` and `BENCHMARKS` to the two repositories, and use the pinned shell.
A compiler is given by an absolute path. All but `counts.py`, `evals.py` and `grew.py` use the benchmarks' `bench.py`,
which wants C built into `$S/bench-build`. I ran `cg.py` and `ab.py` after making them portable; the others only parse.

- `ab.py N OLD,NEW PROGRAM...` least user and system time of N interleaved runs, beside C, with peak memory.
- `split.py FAUN PROGRAM...` user time, system time and page faults, beside C. It needs `fb.py`, from `tools/shared`, in `$S`.
- `hot.py PROGRAM FAUN|c [least %] [size]` where time goes, by function and source line, sampled. It needs `sample.c` in `$S`.
- `cg.py FAUN PROGRAM [size]` the functions with the most instructions.
- `cen.py FAUN PROGRAM [size]` which lists and blocks are live at the peak.
- `counts.py OLD NEW` the compiler's own instructions over the 81 programs.
- `evals.py OLD NEW` instructions of every eval and example whose image changed; outputs must agree.
- `grew.py OLD NEW` which images grew or shrank, on x86-64, wasm and the 6502.
- `foldknobs.patch` reads the folding limits from the environment, for trying other budgets.
