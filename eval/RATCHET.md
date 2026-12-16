# Ratchet

The ratchet is a benchmark suite for the compiler: the frontend, Barb, the backends and the standard library. It says whether a change makes the programs Faun builds better or worse, and where. It is guidance for whoever is making the change, a person or a model, and decides nothing itself.

`just eval::compare [candidate] [incumbent]` builds both revisions' compilers, has each compile the suite's programs and the probes for every target, checks what each program prints against its twin, and measures them. The candidate defaults to this checkout and the incumbent to `origin/main`. The default measures are counts, so they can be compared on a busy machine. `just eval::compare --only NAME` measures only the programs whose names hold `NAME`, for a quick look.

## Choosing an optimisation

Start with a hot loop and ask what work a good hand-written version could
leave out. Prefer removing a traversal, a copy or a large live buffer to
tuning instruction placement. Multiply the saving per iteration by the
iteration count. Look for the same pattern in other programs and
keep the natural spelling fast.

On x86-64 Linux, use the compiler under study and the
[pinned benchmarks](#programs-from-faun-langbenchmarks) in Faun's Nix shell.

```sh
p="$FAUN_BENCHMARKS/suites/goose/sum/main.fn"
faun census --code -o code.json "$p" -- 1000000
faun census -o heap.json "$p" -- 1000000
faun emit barb "$p"
faun emit machine "$p"
```

The code census counts executed target IR operations, including branches.
Use it to find hot functions. Read Barb for repeated traversals and
intermediate values, then Machine IR for copies, checks and state carried
round a loop. Use the heap census to separate allocation traffic from
peak live bytes. Reusing one block can cut allocation
traffic while leaving the peak unchanged. Check that the work disappears
at the next tier.

Put the rule at the [earliest tier](../docs/compiler/architecture.md#where-a-pass-belongs)
that can prove it safe and worthwhile. Prefer Barb while values, effects
and recursion are visible. For example, an invariant traversal can run
once on the first iteration, preserving the empty path. Use Machine IR
when the proof needs layout, aliases, capacity or ownership of storage.
Leave instruction selection, registers and calling conventions to the
target. Reuse existing analyses and pass facts down while they hold.
Test a case that must stay unchanged as well as one that improves.

Run `just eval::compare` for the effect across targets and
[measure the affected suite](#measuring-a-suite) for runtime. Report
executed instructions, elapsed time, peak memory and image size together.
Include regressions and any change in compiler cost. Time ordinary builds
on a quiet machine. If counts and time disagree, repeat in alternating
order and inspect the generated code. Fewer instructions can introduce a
longer dependency chain. Moving an unchanged loop across a cache line
can change its speed. [Goose sum](https://github.com/faun-lang/faun/pull/560)
showed both fast and slow placements of the same 21 bytes.

### Checking for overlap

After a group of related changes, check what each pass still contributes.
Find a program where the rewrite fires, another spelling and a case it
must decline. Use `faun emit --list-passes` and `--after` to locate the
work. A snapshot only shows what happened with the pass enabled.

Build four variants of one revision with both rewrites, each alone and
neither. Skip only the chosen invocation. Keep validation and the facts
other passes need. Check outputs and exit status before comparing costs.
For each metric, compare the saving from A alone with the saving from
adding A to B. If either alone gets the same result, look for a simpler
shared rule. If only the pair wins, check which one enables the other.

Check the ordinary build and the ratchet before removing a pass. A later
invocation of the same rule can act on work introduced by lowering.
Share an analysis only while the program and the IDs it describes stay
the same. Record which workloads and targets would lose the optimisation,
including those where only peak memory or image size changes.

## Measuring a suite

Use the [benchmarks repository](https://github.com/faun-lang/benchmarks)
for full native runs. The ratchet covers selected workloads across
targets. Record both compiler commits and the benchmarks commit. Keep
the programs, inputs, machine and CPU fixed. Use the same benchmarks
revision for both compilers even when Faun's flake pin is older.

From a writable benchmarks checkout on x86-64 Linux, set `before` and
`after` to full commit hashes available on faun-lang/faun. The following
uses the positional selectors in benchmarks at `3e9b5ad`. Each run gets a
fresh directory because the harness reuses matching samples from
`results/` and `build/full.progress`. This also keeps local measurements
out of the published results.

```sh
git rev-parse HEAD
runs=$(mktemp -d)
for rev in "$before" "$after"
do
    mkdir "$runs/$rev"
    git archive HEAD -- . ':!results' | tar -x -C "$runs/$rev"
    (
        cd "$runs/$rev" &&
        nix develop --override-input faun "github:faun-lang/faun/$rev" -c \
            python3 bench.py run goose faun &&
        python3 bench.py report results/*.json > report.md
    ) || break
done
diff -u "$runs/$before/report.md" "$runs/$after/report.md"
```

Use `goose/sum faun` for one program or `faun` for all suites. For a local
checkout use `path:/absolute/path/to/faun` as the override and record its
revision separately. Check the selection with `python3 bench.py check
goose faun` in the same shell. A run checks `expected.out` at check size
and measures at full size. Compare full outputs across compilers too,
especially when only one language runs. Use each suite's `suite.toml`
for sizes, arguments and input files when inspecting individual programs.

Keep both JSON files. Report each separately because passing both to
`report` selects the latest results. Compare per-program samples and
follow the [methodology](https://github.com/faun-lang/benchmarks/blob/main/METHODOLOGY.md).
Use [published results](https://github.com/faun-lang/benchmarks/blob/main/RESULTS.md)
for context. If the compiler removes repeated identical work, distinguish
the saving across repetitions from the cost of one computation.

## What is measured

**The suite** is the programs `WORKLOADS` in [`eval/ratchet.py`](ratchet.py) names, each a `main.fn` beside a C twin `main.c`. The benchmarks, the benchmarks game's eight and MD5 and SHA-256, are read from [faun-lang/benchmarks](https://github.com/faun-lang/benchmarks), as the next section says. The kernels are in [`eval/workloads`](workloads). They have no place there: they are small programs written for the ratchet, without floats where they can be, so that cc65 can build their twins and the programs fit the 6502, or round trips through this repository's example libraries (inflate, png, gzip, perft). Every program is plain Faun, written as one would teach the algorithm, and every twin is C as plain.

**The probes** are in [`probes`](probes). Each shows one behaviour of the compiler: `main.fn` is a short program written the natural way, and `twin.fn` the workaround a library once used in its place, also in Faun, printing the same. Each takes its size as its one argument and prints a checksum of what it built, and `sizes` gives the size on each target it runs on, a line each, such as `x86_64-linux 100000`. The natural spelling is what is measured; the twin says how far the compiler has to go.

**Spelling families** are probes named `family-spelling`, such as `count-fold` and `count-filter`: one computation written each way one naturally writes it, sharing their sizes and their twin. A family's **spread** on a target, its worst spelling's measure over its best's, is a cliff, a spelling that loses an optimisation another keeps, and is reported beside the probes.

**A cell** is one program on one target. The targets are x86-64 Linux, wasm32 WASI and the 6502 under sim65. Both compilers build x86-64 with `--level x86-64-v3`, the compiler's default, named so that a revision from before it was the default is measured at the same level. Each cell has four measures, and lower is better in each:

| Metric  | x86-64 Linux            | wasm32 WASI    | 6502 sim65    |
| ------- | ----------------------- | -------------- | ------------- |
| speed   | instructions            | fuel           | cycles        |
| memory  | resident memory         | memory touched | bytes written |
| size    | image bytes             | module bytes   | image bytes   |
| compile | compiler's instructions | the same       | the same      |

A 6502 program too large for the machine counts by where its image would end. Each target measures at its own input size, in `eval/ratchet.py`'s table or a probe's `sizes`. `just eval::compare --time CPU` also times the x86-64 images, pinned to that CPU, since instructions are not seconds.

The x86-64 report records minor and major page faults from `wait4` for
each image. The terminal table sums the faults over matched cells,
separately for workloads and probes. These counts are diagnostic and
carry no weight in the score.

Where Callgrind profiles an image, the report also records simulated
last-level misses and branch mispredicts. The terminal table sums each
count over matched profiles. The counts carry no additional score weight.

With Valgrind and `prlimit` on PATH, the JSON report also gives
`estimated_cycles` for the suite's x86-64 Faun images. Use
`just eval::compare --cycles all` to include the probes and their reference twins,
or `--cycles off` to omit the estimates. On a Ryzen 9 9950X with four jobs,
simulation took 7.5 seconds for the suite and 31.1 with the probes.
A failed simulation records a `cycle_error` on the affected result.

[Callgrind](https://valgrind.org/docs/manual/cl-manual.html) simulates
32 KiB, 8-way instruction and data caches and an 8 MiB, 16-way last-level
cache, all with 64-byte lines. The estimate adds one cycle per instruction,
data access and taken jump, 10 per L1 miss, 100 more per last-level miss and
15 per branch misprediction. Integer `div` and `idiv` count as 8, 12, 18
or 32 cycles by operand width, rounded allowances informed by
[uops.info's latency measurements](https://uops.info/table.html).
Repeated `movs` and `stos` cost 40 cycles per start plus one per 64 bytes,
rounded up over the image's run. Callgrind counts a destination write for
each element and an extra instruction reference at the end of each
repeat, even an empty one. The estimate replaces the repeat's instruction,
access and simulated branch charges and keeps its cache misses. Zen 5
measurements put a 512-byte copy near 38 cycles and add about one cycle per
64 bytes after that. The model rounds up the start and uses the same
allowance for fills. [Zen 5 measurements on the Linux kernel list](https://lore-kernel.gnuweeb.org/lkml/CAHk-=wjo__Bj3JNw_7E8HhTDUF65LVOApvN0D2cofgotJoqpmg@mail.gmail.com/T/)

The report records the simulator version and weights. The estimate uses
Callgrind's branch predictor and adds costs a real processor can overlap,
such as several independent instructions or a load while other work runs.
Timing on quiet hardware remains the final check.

The x86-64 Faun images give `rep_bytes` beside retired instructions.
A copy or fill counts its length once. Images that may contain a repeat
need Callgrind for this count even with `--cycles off`. A fall in
instructions is noted when the extra repeat bytes could account for at
least half the drop, allowing one scalar memory instruction per eight
bytes. This is a guide to reading the count.

The wasm32 Faun images give `bulk_bytes`, the sum of the lengths passed
to `memory.copy` and `memory.fill`. Where the module has those
instructions, the evaluator measures fuel and memory on the original
module and replays it with a counter in front of each bulk instruction.
`adjusted_fuel` adds one unit per eight bulk bytes, rounded up over the
run. This charges an eight-byte store's fuel per word, a small allowance
beside a word loop's loads, addressing and branches.

## Programs from faun-lang/benchmarks

Benchmarks are written once, in faun-lang/benchmarks, where they are also measured against C, Rust and Go. Performance work in Faun compares against that repository's results as well as the ratchet. The flake's `benchmarks` input is a checkout of it, pinned in `flake.lock`; `nix flake update benchmarks` moves it to the newest commit on its main. The eval, test and default shells name the checkout in `FAUN_BENCHMARKS`, and `GAME` and `FORMATS` in `eval/ratchet.py` are the suites the programs sit in. Without the variable, the ratchet and the tests look for a checkout beside this one, at `../benchmarks`.

The twins are the C programs the benchmarks repository keeps beside its Faun programs: the benchmarks game's own, pidigits' on GMP as the game's is. On the 6502, cc65 builds none of the benchmarks game's twins, for want of floats, 64-bit integers and C99, and those cells have no C to compare against. On x86-64 all of them build, and on wasm32 all but those that link GMP or zlib, which there are none of there. On x86-64 gcc builds them with `-O3 -march=x86-64-v3 -ffp-contract=off`: the level Faun builds for, and no fused multiply-add the source does not write, so that a twin prints the same bits.

Both compilers build the same programs, and a program either cannot build fails the run, as a wrong output does. A change to the compiler that breaks a program, such as a change of syntax, updates the program first: rewrite it, or remove it, on a branch of faun-lang/benchmarks, and pin the compiler's pull request to that branch's commit with `nix flake lock --override-input benchmarks github:faun-lang/benchmarks/COMMIT`. The tests and the ratchet both read the pinned commit.

Removing syntax takes two compiler pull requests, since the incumbent must build every program too. The first accepts both the old spelling and the new; once it is merged, the programs in faun-lang/benchmarks move to the new spelling, which that compiler, now the incumbent, builds. The second removes the old spelling, once no program uses it. The ratchet has no special case for either.

## Reading the report

Every image must print exactly what its twin prints, at a size drawn from the run's seed and at the size measured, and leave with status zero. One that does not is **broken**: that is the only thing that fails `just eval::compare`.

Otherwise each measure of each cell is the candidate's over the incumbent's, and the **score** is their geometric mean, weighed so that each target's metric counts the same however many programs it has, with the probes counting as one more target and compiling as one group. Below one is better.

The verdict uses the same weights. An x86-64 speed cell is **disputed**
when instructions and estimated cycles move in opposite directions, past
0.001% for instructions and 0.1% for estimated cycles. The report lists
both changes. For the verdict the cell counts as unchanged, including in
its family's speed spread. It still contributes its instruction count to
the score. When the counts agree, only one moves, or an estimate is
missing, instructions decide the cell as usual.

On wasm32 the verdict, its flags and its family speed spreads use
adjusted fuel wherever either side moved bulk bytes. Raw fuel still
counts in the score and in the per-target table.

An average can hide a large loss, so beside the verdict the report **flags** every undisputed cell more than 10% worse, a compile more than 25% worse, a memory larger by more than its slack (16 KiB, or 128 bytes on the 6502, and still past it measured again at three quarters of the size, where the heap's arenas fall differently), and with `--time` every x86-64 program taking longer. A flag is something to look at, not a rejection: a change that makes one program 12% larger and everything else faster may well be worth having. **Noted** items include a memory past its slack at one size only, a program taking longer with the same work by every count, and a cycle estimate that moves with steady instructions.

The run prints a table per target, the biggest gains and losses, and a summary; the full report is written to `eval/ratchet/reports/` in the main checkout (gitignored). The x86-64 rows give the geometric mean change of estimated cycles beside the instruction figure, over images with an estimate on both sides. `just eval::noise` measures the incumbent against itself, and should say `quiet`: sizes, fuel, cycles and memory are exact, x86-64 instructions vary by about a part in ten million and the compiler's by about a percent, and the evaluator treats differences within those as none.

## Shortcuts that don't count

Equal output does not prove the work was done, so read the diff of anything that scores well. None of these is an improvement:

- Recognizing a program in the suite or a probe by its name, path, text or hash, or an input by its size or bytes. Barb recognizes what a definition computes by its shape, and a recognition counts when it is that general.
- Precomputed answers: an output, a table or a folded result for the sizes measured.
- Detecting the measurer: fuel, the simulator, the counter or the seed.
- Giving up semantics for a count: a check dropped, an overflow, a full heap or a deep stack no longer reported, memory no longer freed, output no longer written when the program says.
- Moving work where it is not counted, such as into the kernel on x86-64.
- Changing a program, a twin or a size to make a change look better.

## The log

`just eval::compare --log` appends the run's row to [`eval/ratchet/log.tsv`](ratchet/log.tsv): its series, the idea (the measured commit's subject, or `--idea TEXT`), the score, each metric's change, the worst undisputed cell, the verdict with its flags and disputes, and the report. Log the runs worth remembering: an experiment that taught something, and what was merged. [`eval/ratchet/FINDINGS.md`](ratchet/FINDINGS.md) says what the measurements have shown, and is worth reading before trying an idea again. The series is bumped when the measures, score or verdict change, so that rows of one series compare.

After a merge, `just eval::standings` measures `origin/main` against itself and writes [`eval/ratchet/standings.md`](ratchet/standings.md), Faun beside C on every target.
