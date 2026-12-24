# data: how values are represented and stored

Area: list and record layout, storage reuse, and the range solver's matrix.
Programs: richards, blake3, records, scene, cd, sha256, suffix-array, havlak.
Counts are instructions under valgrind at the benchmarks' quick size, against
gcc's C, and exact. Times were taken on a busy machine. Compile figures are
instructions of the compiler. A dev build also counts its own checkers, so
compare dev with dev.

## Landed

| Commit | What | Gave |
|---|---|---|
| b95563242 | FINDINGS: waiting to write an element | a rejected idea, written down |
| 48679c746 | Each reader of a split's first elements gets only those | access-log 196.0M to 139.4M; geomean to C 1.133 to 1.128 |
| 7d7033e47 | Shorter test for it | clippy |
| 74706f17d | One pass takes an element out of its list | +3 -253 lines, all 81 programs unchanged |
| aa25a1067 | The solver reads only the bounds a step moved | compile 0.988 in geomean: camera-pipe 0.759, sat 0.789, nl-means 0.947, gorilla and local-laplacian 0.948; +243 -112 lines; 654 of 654 images the same |

aa25a1067 landed before its rebased tree was tested. The run made afterwards
had one failure, a known one. I shared a target directory with a second
checkout during that run, so by the board's rule it is not settled. The full run
of claude/wip-batch, which holds it and builds every crate anew, settles it.

## Unlanded branches

### data-reader, de0bbd0d8 (on aa25a1067): patterns of more than 4 elements
In claude/wip-batch, as its last commit (ed606b35d when I looked), and tested by
the one full run over all of that. Before that run it had only been
type-checked, and built with other commits beside it. Still owed: images of
every probe, eval workload, example and std with and without it.

`line.split(" ") is [a, b, c, d, e, f]` made a list of the pieces, since the
split was written out for at most 4 elements. Now one limit on what is written
out, 2304, covers both the split's size and the number of elements. +65 -38
with its test. save-load 60.2M to 54.4M, access-log unchanged. That count is
from a build that also held loops' rotate commit.

### claude/wip-rows, here agent/data-rows, 35f969a2f (on aa25a1067): short lists as records
A list whose length is one number wherever the program stores it, at most 16
elements and 32 words, becomes a record of its elements: a row. Barb does it,
in rows.rs and rows/write.rs. It finds the places to a fixed point and writes
out the walks over rows. Three commits, all marked WIP:

1. 2f075e05d, the pass. An earlier build, on 74706f17d, gave right answers for
   all 81 programs. blake3 381.3M to 198.8M, camera-pipe 308.8M to 228.3M,
   sha256 0.990, local-laplacian 0.934. Its tests are not known to have been
   run in this form.
2. aea3575ef, a walk whose rounds each run a loop stays a loop. Built and
   counted with loops' rotate commit beside it: local-laplacian's image is
   26,980 bytes again (it was 68,748), and it no longer gains.
3. 35f969a2f, a walk is written out only to 16 expressions for each element it
   reads or replaces. Type-checked only. The 16 is a guess.

Measured with commits 1 and 2 against aa25a1067, dev builds, with loops' rotate
commit and data-reader also in:

| | run | compile | image | compiler's memory |
|---|---|---|---|---|
| camera-pipe | 302.7M to 223.4M | 1.64 | 22,840 to 24,688 | 38.4 to 43.9 MB |
| richards | 1604.9M to 1686.9M | 1.01 | 21,236 to 18,716 | 31.3, same |
| gorilla | 40.5M with rows on or off | 1.04 | 26,400 to 26,792 | 37.0 to 37.4 MB |
| local-laplacian | 42.2M with rows on or off | 1.07 | 26,980, same | 36.2 to 35.9 MB |

Most of gorilla's and some of local-laplacian's compile cost came with rows
switched off too, so it belongs to the other commits. The coordinator timed
richards at 0.833 (2,353 to 1,960 ms, C 517), and accepts its instruction count
for that. Limits set by the coordinator: compile at most 1.10 on any program
and 1.01 in geomean, no image more than 10% larger, richards no slower, and
blake3 to keep most of its gain.

Open, in order:
- **camera-pipe's compile time.** One function grows from 529 to 2,133 lines of
  Barb: 2 halves, 2 colours and 3 channels make 12 copies of some 130
  expressions. Compile time grows about in step with that, in the solver,
  instruction selection and register allocation; the pass itself is 91M of
  2,274M. Commit 3 should stop it, and may lose camera-pipe's 26%. No limit on
  size alone separates the two programs: camera-pipe is written out from a
  WRITTEN between 512 and 1024, blake3 only from between 1024 and 2048.
- **blake3 on this tree.** No result: the only build could not compile it, for
  a fault in loops' rotate commit (a width asked of a natural in
  word_rotates.rs), which loops is fixing on `loops-rounds`. That commit counts
  a rotate as one operation in the unroller and waits for rows. In an older
  build rows cost blake3 1.23 in compile, over the limit; not measured since.
- **Size.** +1,765 lines without tests. Look for what it makes needless:
  `StoredLength::Exact` in data_layout/list.rs, known-length cases in lowering,
  parts of unpack. I have not checked any of them.
- **Checks still owed:** all tests, clippy, images of every program, probe and
  example with and without it, counts over the 81.

### Superseded, nothing in them is needed
data-orders, data-orders2 and data-lint have landed in another form.
data-clear, data-rows (not agent/data-rows), data-try, data-next, data-knob and
data-knob2 are older forms, or builds with switches read from the environment.

## Fixed and bounded lists in storage
Rows is the fixed form, in memory as well as in values, so no second is wanted.
richards' queued packet goes from 32 bytes in a buffer with a 48-byte header,
plus a counted block for its letters, to 8 bytes in a buffer with a 24-byte
header. That header is for elements without claims, so a packet needs none
(read from `faun emit storage`). Bounded elements other than bytes: I found no
program for them, reading layouts and sources and measuring nothing. scene's
children are nodes, so they cannot lie in the node; respond's order lines pass
64 bytes; sat's 60 values belong to one solver and are read at unknown places;
n-body's bodies are over 32 words. The coordinator agreed.

## Ideas not started, best first
1. **A record that fits a word, carried as that word** through joins and loops.
   With rows, richards unpacks and packs a packet at every move, about 13
   instructions each. No estimate for the whole. calls has a pass that peels
   `handle` (branch calls-settled, 7e46258fe, untested), alone +1.6%.
2. **blake3 loads each word byte by byte**, with 4 bounds tests a word. One
   test for the block would do.
3. **Fewer solver walks.** On raytrace ranges took 195M of 1,018M, in 491 walks
   of 67 definitions (passes measured it). In camera-pipe with rows,
   `induction` in solve/walk.rs is 195M of 2,274M: it tries every pair of
   parameters against every unchanging one.
4. **sha256** (1.42x) needs unrolling by a factor, which is loops' work.
   **suffix-array** (1.72x) is bounds tests and fills.

How far richards could go, by editing a copy of the program, at 100,000 rounds:
166.3M as it is, 148.2M when each step puts the whole task back once
(put-back.fn). A pool of packets written by hand, in place of immutable
values, took 84.2M; I have not kept that program.

## Tried and dropped
- Waiting to write a list's element until it is read: in FINDINGS. The draft is
  deferred-writes-draft.rs.
- calls asked about lists in fewer than three words. `agreed.rs` already finds a
  start that is always 0. The header holds no length, and slices share buffers.

## Tools, in tools/data/
- `self.py CALLGRIND REGEX N`, `incl.py CALLGRIND REGEX...`: cost by function,
  exclusive and inclusive, in a few lines.
- `mem.py BIN[,BIN] PROGRAM...`: the compiler's peak memory. `knob.sh BIN
  PROGRAM... < settings`: compile cost and image size for each line of
  environment settings. Both take the benchmarks checkout from `BENCHMARKS`.
- `asm.py BIN CALLGRIND [FN]`, `mix.py BIN CALLGRIND FN`: counts by machine
  instruction, and by kind. Run callgrind with --dump-instr=yes.
- `orders/`: random steps on the old and new solver matrix, compared.
  `rustc --edition 2024 -O m3.rs`; must end in "differ 0". To test a change,
  copy domain.rs over new.rs.
- `richards/put-back.fn`, `put-back-letters.fn`: the edited copies. They bind
  names again, which the new rule forbids.
