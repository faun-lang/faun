# Memory: programs whose peak is far above C's

## First: measure the batch's build (not done)

The read rule went into agent/batch untimed on a quiet machine, and its peaks there are not measured.

1. error-handling, parser-combinators and fasta: time and peak memory, against a build of 40de0cb0f or aa25a1067
   (they differ only in how the compiler works out ranges; that their images are equal is expected, not checked).
   Expected: error-handling about 33 MB instead of 210 and faster, parser-combinators 0.4 MB instead of 75 and
   faster, fasta unchanged at about 38 MB.
2. That no program's peak rose: `mem.py FAUN $(ls programs)`, 5 minutes for all 81, against
   `tools/memory/peaks-40de0cb0f.txt`. A change of 3 MB or 5% deserves a look: single runs differ by a few MB
   (csv-stats 638 to 641).
3. Instructions of all 81, `fb.py count`: the read rule should move only the first two, to 0.974 and 0.990.

## Where memory stands

Peak memory (resident, full size) over C's: on 23 December, and with the read rule or, where that changes
nothing, at 40de0cb0f. The falls in the last three rows are not from my work; I did not look for what caused them.

| program | before | now | what holds it |
| --- | --- | --- | --- |
| error-handling | 209.5 MB, 88x | 32.7 MB, 14x | the report it builds before printing |
| parser-combinators | 75 MB, 32x | 0.4 MB, 0.2x | done |
| fasta | 35-39 MB, 15-17x | unchanged | output built whole; a version by hand that writes in pieces takes 0.1 MB |
| word-frequency | 88 MB, 12x | unchanged | one table of 87 MB, with its room to grow |
| csv-stats | 641 MB, 10x | unchanged | 2M rows of 240 bytes, see below |
| access-log | 16 MB, 6x | unchanged | 93 chunks of input kept for a few names |
| group-by | 767 MB, 4.4x | 705 MB, 4.0x | 695 MB in lists of purchases of 56 bytes |
| reverse-complement | 341 MB, 3.5x | 319 MB, 3.3x | input chunks, records and output, all at once |
| conjugate-gradient | 305 MB, 2.5x | 277 MB, 2.2x | 500,000 rows, each its own list |

Checked: every figure in the first two rows and csv-stats' and group-by's blocks. Believed, from
sources and block counts: the last column for fasta, word-frequency and reverse-complement.

## Landed

- **40de0cb0f, a loop nothing reads is kept unless it is seen to end** (+826 -41). An endless loop
  before `host.println!` used to be dropped. 0 of the 81 images changed, compile instructions +0.2%
  (measured on the build just before the landed one).
  The coordinator has decided that the merge of main replaces it with main's own fix: build nothing on it.

## The read rule: branch agent/memory-reads

State, 24 December 05:04: **not landed.** Tip 5c3bcca5c, on aa25a1067. It is in agent/batch, whose one run lints
and tests it with everyone's work. It compiles with its tests. Not run on it: clippy past the barb crate, the full
tests, the counts over all 81. The numbers below are from an earlier version that differs in names and in how
functions are split.

- **What it does.** `read_lines!` followed by one fold no longer builds the list of lines: the fold
  runs in the reader's loop. `crates/barb/src/fuse/carried.rs`, a pass named "carried" after "reread".
- **When it may.** The user approved it with these limits, each with a test in
  `crates/cli/tests/compiler/carried_folds.rs`:
  - only a loop defined in std or the target's packages (`Function.in_library`, set by the frontend);
  - only the read itself and closing its file may lie between the read and the fold;
  - the loop may leave without its list only because a read failed or the bytes are not text;
  - no condition of the program between them, and no other use of the list but its size.
- **What a program can notice:** a line whose own work never ends can stop it before an error further
  down the input is reported. `docs/language/computation.md` says so.
- **Numbers.** error-handling: memory above, instructions 0.974, time 0.892. parser-combinators: 0.990
  and 0.944. Time is the least of 11 runs in turns on the shared 4-core machine; time it again. No
  other image of 403 programs (eval, examples, the 81) changes on x86-64, wasm32 or the 6502. Compile
  instructions +0.1%, range not looked at one by one.
- **Commits:** a small restructuring of `Fusion`, a test helper for a failing read, the rule,
  FINDINGS, and two small repairs.
- **After the merge of main:** the test finds the loop by its name, `lines_after!`. If main's reader
  names or shapes it differently, the first test in the file fails. Check then with
  `faun emit barb`, on a program that folds `read_lines!`, that no list of lines is built.

Superseded, keep only to look at: agent/memory-next and agent/memory, the same rule for every pure
loop that returns a list in a field. It gave 3 MB on fasta and 1-2 MB on small programs, and cost
particles 17% more instructions when it carried folds of floats, so only the reader part was kept.
agent/memory-next-old, deleted, was 617cc6c9b: the same commits on an older base (checked by range-diff).

## Not started, in order

The first four are counted, not built. "Live" is heap in use at the peak, by `faun census`, 24 December.

1. **List headers from 48 to 24 bytes where the elements are heap values.** The coordinator wants this
   after the merge of main. Worth 46 MB of 647 in csv-stats, 6.5 of 72.5 in scene, 1-2 in concordance
   and save-load. The words now: block size, count, capacity, first and end of live slots, variant.
   origin/buffer-derived-capacity (bdf640ede, 8 December) did it: code for each family of buffers
   replaces the variant, the block's size gives the capacity, one word holds the live slots. Write it
   anew, the files have moved. Bar: no program over 1% more instructions, and fewer lines if possible.
   origin/buffer-allocator (7c7422510, 9 December) went on to 8 and 16 bytes and is much larger: +779 -91
   in its last commit alone. Nothing records why either stopped. Neither had a pull request.
   Going to 8 and 16 would save 61 MB in csv-stats, 30 of 518 in records, 15 of 290 in deltablue,
   15 of 156 in graph, 8.7 in scene, 7.6 of 202 in conjugate-gradient, and under 4 MB in all others.
   Speed is not measured. The table for all 81 is in `tools/memory/lists-all-81.txt`.
2. **One source for each record of texts.** The largest gain known: pieces cut from one line stored as
   one buffer and a 4-byte start and length each. Up to 290 of 647 MB in csv-stats (a row of 240 bytes
   becomes 88) and up to 40% of 695 MB in group-by (56 becomes 32). To prove: every piece in a record
   is cut from one buffer, on every path that makes such a record, and starts and lengths fit 4 bytes.
   One source for a whole list does not work: the reader hands out chunks of 64 KB, about 1,000 of them.
3. **csv-stats' unused slots: 96 MB.** A row has 8 slots of 24 bytes and its line fills 6.
   - The coordinator asked if `split` could count its pieces first. Not from what it has: the
     number `split_into.counted_runs` carries is the bytes of the current piece, not how many pieces
     there are. It would take a scan of the line for the separator before the split, then a buffer
     of that size. That is the simplest way and helps every `split`; the scan's cost is not measured.
   - Cutting a list when it is stored helps only this program. It must decline where a list read from
     that place may be extended later, or graph's build becomes quadratic. Upper bound for the test
     alone, guessed at 8 instructions a list: havlak 2.2%, merge-sort 2.0%, interpreter 1.4%.
   - Large lists have nothing to gain: from 128 KB a block is its own mapping and its unwritten end is
     not resident.
4. **Copy a small piece that would keep a large buffer: access-log, 5.8 of 6.8 MB live.** The coordinator
   and I would not build it for one program. "Copy when small" is wrong: csv-stats stores 12M pieces, and
   copies of 32 bytes or more would take 384 MB to free 71. A rule with a bound: each buffer has a
   budget of 1/8 of its size, a stored piece is copied and charged to it, and once it is spent later
   pieces share the buffer. Worst case 1/8 more memory. It needs a word in the buffer and a test at
   every store of a piece.
5. **Output written in pieces: fasta.** Text built whole and printed once could be written as it is
   built. Not designed. It must not print before something that can still fail or not end.

## Failed or dropped

In eval/FINDINGS.md, last commit of agent/memory-reads: carrying folds through every loop, building a
table's rows while reading (csv-stats 636 instead of 641 MB), and the figures of 1 and 2 above.

## Scripts, in tools/memory/

`SCRATCH` stands for the old scratch folder: replace it first. It held `fb.py`, the coordinator's script, and
`bench-build/`, which that fills. Mine was its folder `m/`, with the compiler `faun-reads` and `census/`.

- `mem.py FAUN[,FAUN2] PROGRAM..`: resident peak and time at full size, over C. Absolute compiler paths.
- `census.py full|quick PROGRAM..`: `faun census` for each program into `SCRATCH/m/census/`; about 7 minutes for all 81.
- `lists.py`: from those, live lists, mean size and how many are made.
- `differ.py OLD NEW`: names each program of eval, examples and the 81 whose image differs, on three
  targets. About 3 minutes. Absolute compiler paths.
- `firstdiff.py OLD NEW FILE [LINES]`: the first machine pass after which two compilers differ.
- `lines.py FILE`: Rust functions near clippy's limit of 40 lines, without waiting for clippy.
- `spare.txt`: instructions of 24 programs at quick size, behind the upper bounds in 3.
- `hand/`: rewrites by hand of csv-stats, error-handling, fasta and parser-combinators, which show
  how low each can go. They are experiments, never to go into the benchmarks.
