# passes: cold compile time, and fewer, simpler passes

Goal I was given: cut instructions and wall time of a cold `faun build` by a third, with fewer passes and
simpler interfaces. "Checked" means I measured or ran it; "believed" means I did not.
Paths are those before main's rename (crates/ is now src/).

## Landed on claude/magical-fermi-my52ah

| commits | what | lines | compile instructions, geomean of 81 programs |
|---|---|---|---|
| up to 0ac647e44 (3) | first set | +686 -820 | 0.862 of the starting compiler |
| f0fa039cc | repair of a mistake in that set: values nothing writes stayed after pruning | +118 -6 | |
| 5b0924af3..68c6e9929 (11) | each machine pass is one row of a table (optimize.rs, prepare.rs); hashing, sinking, library clauses read when asked for | +795 -583 | 0.856 of the head before it; 654 of 654 images identical |

All together 0.728 of the starting compiler (checked at 68c6e9929, valgrind, the 81 programs that have a full
size). The goal is 0.667. Wall time, one machine, before and after the last set: fibonacci 86 to 46 ms, raytrace
274 to 184, csv-stats 302 to 290, interpreter 120 to 102, lz77 47 to 43, json 150 to 158. These are noisy.

## Branches, in the order they go on

**1. agent/passes-barb, d933785ca, on aa25a1067. Four commits, +177 -200. Should be landed first.**
Cached call graph (`Program::graph()`), terms of a sum ordered by themselves and not by their text, the bindings
of a body being rewritten kept in one place, symbols chained by hash. Barb and frontend only.
- Checked: `cargo check --tests` of barb, machine, driver and faun on this exact branch.
- The first three also ran in live2's tests (barb, machine, frontend), where the one failure is in the machine
  tests. The fourth has only been checked. Not run on this branch by itself: tests, clippy, images, counts.
- Believed: images stay identical. Of live2's compile gain below, I do not know how much is from here.
- Next: images, counts, full run, land. It meets main's version of ends.rs in crates/barb/src/calls.rs.

**2. agent/passes-live2, the last commit on it is WIP. On aa25a1067. NOT to be landed as it is.**
One analysis, copies.rs, replaces agreed.rs, echoes.rs, steady.rs and prune's forwarding. One analysis,
liveness.rs, replaces prune's reader and the unread-parameters pass, and leaves out functions nothing calls
(one in ten of a program's). Three commits are the same as in passes-barb, so a rebase onto it drops them. The
branch without its WIP commit is +2454 -2979 in 53 files.
- Tested without the WIP commit: 1176 of 1177 tests of machine, barb and frontend pass.
  `answers_the_tags_every_arm_knows` finds 4 branches where 5 are expected. I have not looked into whether that
  is a better program or a wrong one. The other crates' tests and clippy have not run.
- Counted without the WIP commit, against m/faun-hang5 (a build of memory's change that became 40de0cb0f): every
  output is right, but the programs are slower. 81 programs, geomean 1.13; 29 are over 3% worse. Worst: blur 13.7,
  matmul 3.5, nl-means 3.4, local-laplacian 2.4, scene 2.1, spectral-norm 1.8, primes 1.7, blake3 1.4.
  eval's 136 workloads and probes: 1.065, worst sieve and spectral-norm 1.7. All numbers:
  tools/passes/count-live2.txt and probes-live2.txt.
- Compile on six programs: 0.983 (fibonacci 0.966, json 1.001).
- The WIP commit has passed `cargo check` only. It is for primes: a loop's start is first taken for a constant,
  that reaches the next round, and so a value every round hands on unchanged is found to vary.
- Found and fixed on the way, all by counting, none by a test: a grown list read as the first empty one (this one
  gave wrong output); a list read from before the branch or loop that carries it, so claimed again and copied
  each round (conjugate-gradient 70 times the instructions, access-log 24, concordance 133); what a loop's last
  round answers read from before the branch, after which rotate and byte-lanes no longer know the loop.
- Believed: the float programs above lose vector loops for the same kind of reason. I have not looked at one.
- Next: count again with the WIP commit. For what is still slow, run `tools/passes/cd.sh PROGRAM claims`, then
  `target`, and find the first pass (`--after=`) whose output differs. If it is always a loop a later pass no
  longer recognizes, let copies.rs read less before legalization, where steady.rs did not run at all.
- Then try the faults in tools/passes/copies.mut: with no copy read, `forwards_only_unchanged_scalar_fields`
  must fail; with nothing standing apart, the two new list tests must. This has not been run.
- To land it in two, copies.rs goes first; liveness.rs is written on top of it.

**Superseded, nothing to take from them:** passes-live3, passes-live4 and passes-graph (earlier states of live2),
passes-next (live2 plus the symbols commit, now in passes-barb), and agent/passes (68c6e9929, landed).

**agent/passes-keeps, 42ef06514, an idea, on the old f0fa039cc.** A pass may say that it changes nothing in a
function (`Pass::keeps`), whose body is then copied in one piece. On csv-stats the passes over loops alone cost
about 23M of 960M instructions, so I estimate 1 to 2%. Its commit holds other changes too: take only rewrite.rs
and the `keeps` functions.

## main's loop flag (`Region::may_hang`) and liveness.rs

Read from main's commits 3f2f73ad4 and 1bb3f22ad; not built. It makes liveness.rs a little simpler.
- `Marking::acts`: drop `Op::MayNotEnd`. A loop is needed if no Break leaves it, or if its body's flag is set and
  it still has a Continue. `self.exits[body]` lists its exits.
- Calls: no change. `effects != Effects::Inert` covers `MayHang` as it did `Unending`.
- prune.rs: main's changes to `Read` go, since `Read` does. Keep main's header comment.
- copies.rs never drops a loop. Its tests call `b.may_not_end()` twice, which becomes `b.may_hang()`.
- A pass that writes a loop's body without `Rebuild::region` must carry the flag over. These files call `loop_`
  themselves and I have not checked which need it: branch_bounds, byte_lanes (with sums and folds), shifts,
  counters (with address and division), split, sink, fit, rotate, hoist, accumulate, called_loops, frame_calls.

## Not started, best first. Shares are of csv-stats, 960M instructions, unless said

1. Release build with fat LTO and one codegen unit, for release.yml and flake.nix; and mimalloc's `v2` feature.
   trydist.sh builds both. Never run. mimalloc is 94M; a plain `mi_malloc` for alignments up to 16 might save 2 to
   3% (estimate) but needs a small unsafe allocator.
2. What each pass earns: skipscan.py switches each off, builds the 81 programs and counts. Never run on a compiler
   whose counts are right. Look first at the small ones (lines): high_products 74, steady_words 123,
   select_compare 193, late_steps 192, chain 218, late_release 224, append_arms 297, guarded_naturals 313,
   index_sums 369, joined_loads 397, branch_bounds 401. Ask whoever owns the area before deleting.
3. The range solver, 121M: its limits WIDEN and NARROWINGS in crates/barb/src/solve.rs. skip.py makes them
   settable (FAUN_WIDEN, FAUN_NARROW). I promised data these numbers and have none.
4. Reading the library snapshot costs 15M in every compile, 13% of fibonacci's 116M: read each module's
   interface once something asks for it.
5. Runtime routines are about 90% of fibonacci's machine IR and go through every late pass.

## Tried and dropped

Allocating x86-64 registers of functions in parallel; caching optimized runtime routines for each target; a
hand-written bump allocator. None is in FINDINGS.md.

## Scripts, in tools/passes/

They name this session's scratch folder (`S=...`) and /home/user paths, so change those first. try.sh, chk.sh,
trydist.sh and landrun.sh expect a worktree at $S/wt/passes.
- `fbm.py count|compile FAUN[,FAUN2] [PROGRAM...]`: a copy of the shared fb.py that others can import.
- `cnt.py PROGRAM EXE...`: instructions of built programs, output checked. `cd.sh PROGRAM [STAGE]`: diff of one
  stage of two compilers with the numbers of values left out.
- `each.py OLD NEW`: eval's workloads and probes, checked and counted, then how many images of examples, std and
  tests change. `passes-images.py OLD NEW`: which images differ on three targets.
- `skip.py TREE`: puts private switches into a tree (FAUN_SKIP=pass,pass). Never commit it. `skipscan.py FAUN OUT`.
- `selfs.py`, `callers.py`, `incl.py`, `cgtree.py`: read callgrind profiles. `reach.py`: functions nothing calls.
- `landrun.sh BRANCH NAME`: clippy, the tests of ten crates and release builds of the branch and its base.
- `copies.mut`: the faults described above.

What cost most time: tests stayed green while programs ran up to 133 times slower. Count before believing a run.
