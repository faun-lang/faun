# Native benchmark measurements

Each section describes the revision that it was written for. The commands, scripts
and paths in the older sections are from before the compiler was split into crates.
[The README](README.md) has the current ones.

## Keeping local records in SSA

We compared `47510ebcf` with `e6440a005` on Linux x86-64 using Rust
1.99.1, locked release builds, stock Faun from main at `8035d5461`
and benchmarks at `88f7d1b`. The compiler, assembly and build scripts
grew from 16,234 to 16,380 physical lines, including the verifier tests.
The executable grew from 2,696,800 to 2,708,888 bytes.

A local record now names its field operands directly. When nothing
uses the pointer, the normal backwards walk that assigns registers
skips the allocation. [The record tests](tests/programs/records)
exercise projections, spreads, branches and folds, including a record
that has to cross a call and enter a list.

The same 40 of 81 benchmark roots compiled on both revisions.
They matched stock in 659 runs and the checked-in answers in 40 runs.
The verifier checked those 40 programs and 473 generated programs.
All 293 release tests passed across the Tiny and syntax crates. Formatting
and strict Clippy passed in dev and release. For 500 random programs
starting at each of seeds 1000 and 310000, 914 matched stock, Tiny
rejected 76 and stock rejected 10 that Tiny accepted.

### Cold builds

We shuffled the two compilers on one CPU, with a fresh process and
output directory per build. Across 61 trials on each of the 40 programs,
the median of per-program wall time ratios was 1.000. A repeat after
the differential tests finished gave 1.008. The median of program medians
on the repeat went from 1.357 to 1.364 ms and peak RSS stayed at 2,308 KiB.
The 40 executables together went from 394,112 to 394,023 bytes.

The ten existing `bench.py scale` cases at 12 levels gave median wall
time ratios of 1.012 and 0.977 across 51 and 61 trials respectively.
The new `--only records` case constructs and updates a record in each
of 2,048 leaf functions. It took 8.538 vs 7.846 ms in the first run
and 14.343 vs 12.518 ms in the second. Its executable shrank from
636,054 to 461,583 bytes.

### When to carry fields

We ran 250,000 steps with records of natural numbers. A fold rotated the
fields and incremented each one. A separate map followed by a sum built
two records per element and read the fields of the second. These are
median process times in ms over 15 shuffled trials.

| Fields | Fold before | Fold after | Map before | Map after |
|---:|---:|---:|---:|---:|
| 1 | 3.815 | 0.778 | 5.461 | 0.328 |
| 2 | 4.141 | 0.780 | 7.041 | 0.675 |
| 4 | 4.198 | 1.060 | 9.573 | 1.042 |
| 8 | 4.466 | 1.605 | 14.321 | 1.871 |
| 14 | 5.921 | 3.099 | 22.161 | 2.765 |

The four-field map and the four- and fourteen-field folds went from
two direct calls to the record allocator in the generated code to zero.
Storing a fourteen-field record in a list and using another as a
fallback still needed both calls.

Splitting an existing pointer added two allocation sites in N-body
and one in Raytrace. Their vector helpers need pointers. Leaving all
incoming pointers intact lost the speedup in Iterators. Its inner
fold unpacks the accumulator at the start of each step. The compiler
now carries scalar fields for a local seed or when the first lambda
parameter unpacks the state. The final binaries have the original
number of allocation sites in N-body and Raytrace, and one fewer
each in Particles and Varint.

The following programs produced identical output on larger inputs.
Times are median ms over 41 shuffled trials after two warmups. Particles
and Iterators also improved in a shorter 15-trial run. Varint was within
0.2% in that run and slower in the repeat. Camera Pipe slowed down in both.

| Program | Input | Before | After |
|---|---:|---:|---:|
| Particles | 1,300 | 24.181 | 17.257 |
| Iterators | 70,000 | 15.216 | 11.344 |
| Varint | 70,000 | 8.943 | 9.673 |
| Raytrace | 192 | 31.934 | 31.468 |
| N-body | 18,000 | 23.939 | 23.612 |
| Dijkstra | 20,000 | 24.557 | 23.863 |
| Camera Pipe | 240 | 22.689 | 23.231 |

### With the new command line

We repeated the comparison with the CLI changes on both sides, from
`671488da0` to `7f2b5378d`. This takes the line count from 16,890 to
17,036 and the compiler from 2,833,944 to 2,845,152 bytes. All 301 release
tests passed, along with workspace formatting and strict Clippy in both
profiles. Merging the CLI changes into the record experiment preserved
every executable byte for 40 benchmarks, 184 test programs and 473
random programs.

Over 61 cold builds per compiler and root, the median of program medians
went from 1.259 to 1.288 ms. The median per-program ratios were 1.013
for wall time, 1.000 for CPU time and 1.003 for peak RSS. Across 41
trials of the generated programs, the ten original cases had a median
wall time ratio of 1.006. The record case fell from 8.644 to 7.798 ms.
These runs show a gain on record-heavy code and a small wall time cost
on the real programs.

## Splitting the compiler into crates

The compiler now calls its target through a trait object, once for each function.
We compared it with `2aa4ae1c1`, the revision before the split. Both compilers
write the same bytes for the 224 programs that they can build among this
repository's Faun files and the benchmarks at `88f7d1b`.

We built each of the 40 supported benchmark programs 120 times with the `tiny`
profile and static linking, in random order on one logical CPU. We also built ten
generated programs of 4,000 to 8,000 lines 101 times each.

| Input | Ratio of build times |
|---|---:|
| 40 benchmark programs, median | 1.005 |
| 10 generated programs, median | 0.990 |
| 10 generated programs, range | 0.984 to 0.999 |

A second copy of the old compiler took 1.000 times as long as the first on the
benchmark programs.

## Several data types

The compiler can now build programs with several data types, fields of any
type, type parameters and nested patterns. That adds six benchmarks to the 34
that `a045f445c` builds: Deriv, Expression Problem, Merge Sort, N-Queens, Rbtree
and Sort Shapes. All 699 outputs on small inputs match stock Faun. We used Linux
x86-64, Rust 1.99.1, release builds and benchmarks `88f7d1b`.

The table gives median times of five or nine runs in milliseconds. These programs
allocate more memory than stock because freed cells wait for the
[collector](CORE.md#collecting-garbage), while stock reuses them immediately.

| Program | Size | Stock | tiny-core | Ratio | Peak memory, MB |
|---|---:|---:|---:|---:|---:|
| Deriv | 10 | 1,090 | 1,618 | 1.5 | 383 and 535 |
| Expression Problem | 22 | 311 | 492 | 1.6 | 161 and 280 |
| N-Queens | 11 | 24 | 45 | 1.9 | 14 and 17 |
| Sort Shapes | 1,000,000 | 155 | 293 | 1.9 | 15 and 122 |
| Rbtree | 1,000,000 | 352 | 1,186 | 3.4 | 39 and 246 |
| Merge Sort | 1,000,000 | 145 | 634 | 4.4 | 14 and 241 |

We also built each of the other 34 programs 120 times with `6497b8655` and with
data types merged into it, using the `tiny` profile, and the matching functions
60 times. The order was random and the times are medians in milliseconds on one
logical CPU. A shorter run also gave a ratio of 1.005 for the programs.

| Input | Before | After | Median ratio |
|---|---:|---:|---:|
| 34 benchmark programs | 1.736 | 1.748 | 1.005 |
| 2,047 functions that match a tree | 7.208 | 7.420 | 1.029 |

We ran each of those 34 programs 11 times, and 31 times where that showed a
large change. Regex NFA takes less than half as long as before, and CRC32 takes
10% less time. The repeat didn't confirm any of the increases.

Of 500 random programs from seeds 500000 and 510000, 454 ran like stock, 40
were unsupported and 6 were invalid. For the last 200 the compiler was built
with `TINY_STRESS=1`, which collects at every small allocation.

## Sharing aggregate layouts and storage

We compared `99969761c` with `0cd5d9c1d` on Linux x86-64 with Rust
1.99.1, locked release builds, benchmarks `88f7d1b` and a separate
stock compiler from main at `8035d5461`.

The core, assembly and build machinery shrank from 13,754 to 13,649
physical lines. The 105-line net reduction fell short of the 500–800
line goal. The release compiler went from 2,590,152 to 2,580,440 bytes.

* Branches, patterns and folds read consecutive tuple fields. A width
  at the start of each group preserves nesting. A fold can now carry
  `(a, (b, c))` and reject a step returning `(a, b, c)`.
* A specialization records its return layout and ownership rule together.
  The checker allocates field constraints only for open records. Each
  list value can record its length and leaf type in the same entry.
* Looking up a returned length at every use made a stress case with
  5,000 calls to `.size()` take 11.2 ms instead of 3.5 ms. Propagating
  lengths when emitting list-valued calls brought it back to 3.1 ms.
* Ownership analysis and register allocation share a loop operand walk.
  Small arrays, records, recursive cells and large integers draw from
  the same arena. The emitter includes runtime routines starting at the
  earliest group needed by any call.

Both versions accepted the same 559 inputs across 81 benchmark roots,
500 generated programs, 51 Tiny cases and 219 examples. All 34 supported
benchmarks matched stock on 609 checks. Renaming 86 library methods
and rebuilding produced 34 identical images. Syntax results matched on
404 files. All 75 release tests passed. The verifier checked 34 roots and
473 generated programs. Workspace formatting and strict Clippy passed
for both crates with all targets in dev and release.

Differential tests caught 11 cases where allocating a string overwrote
large integer digits in the new shared arena. The formatter now reserves
the destination before borrowing scratch space. After the fix, across
500 programs each from seeds 1000 and 310000, 914 matched stock, Tiny
rejected 76 and stock rejected 10 that Tiny accepted. We also checked
interpolation with inputs from 19 to 1,024 digits.

We shuffled compiler order on one logical CPU with a fresh process and
output path per build. Over 61 trials per compiler and root the median
of the 34 program medians went from 1.238 to 1.207 ms. The median of
the per-program ratios was 0.995 for wall time, 1.002 for CPU time and
1.053 for peak RSS. Median compiler peak RSS rose from 2,172 to 2,292
KiB. Total executable size fell from 288,363 to 287,718 bytes.

For 13 levels and 41 trials per compiler in `throughput.py`, the
median wall time ratio across ten workloads was 0.965. Times are in
milliseconds. Rates include signatures.

| Workload | Before | After | After, thousands of lines/s |
|---|---:|---:|---:|
| scalar inferred | 10.616 | 11.091 | 739 |
| scalar declared | 12.974 | 12.257 | 1337 |
| tree inferred | 14.605 | 14.061 | 1165 |
| tree declared | 14.981 | 14.248 | 1725 |
| apply inferred | 28.712 | 27.446 | 597 |
| apply declared | 28.445 | 29.449 | 834 |
| bindings inferred | 17.147 | 17.058 | 480 |
| bindings declared | 16.488 | 16.567 | 989 |
| lambdas inferred | 14.009 | 13.030 | 629 |
| lambdas declared | 15.137 | 14.626 | 1120 |

At 12 levels and 31 trials, inferred fold went from 6.114 to 6.108 ms
and declared fold from 7.023 to 6.737 ms.

The eight larger runs below produced the same output on both versions.
Times are median process times in ms over 20 shuffled trials after two
warmups, including startup.

| Program | Input | Before | After |
|---|---:|---:|---:|
| matmul | 240 | 17.270 | 21.430 |
| local-laplacian | 192 | 40.069 | 37.580 |
| nl-means | 96 | 32.739 | 32.158 |
| regex-nfa | 2000 | 16.919 | 16.874 |
| jacobi-2d | 70 | 12.639 | 13.153 |
| raytrace | 192 | 29.135 | 28.303 |
| graph | 20000 | 22.810 | 23.115 |
| dijkstra | 20000 | 31.791 | 27.982 |

Matrix multiplication slowed down. In a separate 31-trial experiment
it took 18.94 ms before and 21.98 ms after. Moving the new image's code
and data 16 bytes later without changing instructions brought it to
17.70 ms. That shift also increased Graph from 21.98 to 23.81 ms and
Dijkstra from 28.41 to 30.28 ms. We kept the original placement rule.

## Keeping less work between stages

We compared `26cea5e4c` with `fe99d0b53` on Linux x86-64 using Rust
1.99.1, locked release builds, benchmarks `88f7d1b` and a separate
stock build from main at `8035d5461`.

The compiler shrank from 14,038 to 13,754 physical lines including
assembly, tests in the core and build machinery. The release binary
went from 2,601,192 to 2,590,152 bytes. The 284-line net reduction
fell short of the 500–800 line target.

* Library calls use catalogue slots and the same file index as user
  calls. A concrete declared result needs no fresh type variable.
* Only lambdas passed as arguments enter the closure table. The
  checker binds captured names as it creates the SSA parameters.
* A list layer adds a fixed stride to the type tag. This also works
  for records, so wrapping and unwrapping need no conversion tables.
* The builder counts simple checked row updates during emission.
  The ownership walk tracks the next consumer while computing liveness.
  The emitter chooses register homes for loop inputs in one reverse scan.
* Word and large integer routines share allocation and conversions.
  The two sorts share their indices and the final gather. Replacing
  the word radix passes with the general merge made a 100,000-key run
  take 12.3 ms instead of 4.4 ms. We kept the radix passes.

Both revisions accepted the same 559 inputs across 81 benchmark
roots, 500 generated programs, 51 Tiny cases and 219 examples. All
34 supported benchmarks matched stock on 609 checks. Renaming 86
library methods and rebuilding produced identical executables for
all 34. Syntax results matched on 404 files. All 75 release tests
passed. The verifier checked the 34 roots and 473 generated programs.
Workspace formatting and strict Clippy passed, including all targets
of both crates in dev and release.

Across 500 programs each from seeds 1000 and 310000, 914 matched
stock, Tiny rejected 76 and stock rejected 10 that Tiny accepted.
There were no differences on programs accepted by both.

We shuffled compiler order on one logical CPU, with a fresh process
and output path per build. Across 61 trials per compiler and root,
the median of the 34 program medians went from 1.140 to 1.137 ms.
The median per-program ratios were 0.997 for wall time, 0.994 for
CPU time and 0.968 for peak RSS. The 34 executables together shrank
from 296,000 to 288,363 bytes.

For 13 levels and 41 trials per compiler in `throughput.py`, the
median wall time ratio across ten workloads was 0.997. Times are
milliseconds. Rates include signatures.

| Workload | Before | After | After, thousands of lines/s |
|---|---:|---:|---:|
| scalar inferred | 11.010 | 11.126 | 736 |
| scalar declared | 11.500 | 11.084 | 1478 |
| tree inferred | 13.838 | 14.164 | 1157 |
| tree declared | 13.964 | 13.536 | 1816 |
| apply inferred | 21.944 | 21.674 | 756 |
| apply declared | 21.203 | 21.325 | 1152 |
| bindings inferred | 17.178 | 18.479 | 443 |
| bindings declared | 16.949 | 16.299 | 1005 |
| lambdas inferred | 13.379 | 13.110 | 625 |
| lambdas declared | 12.257 | 12.393 | 1322 |

The largest change was inferred bindings. An independent 83-trial
repeat went from 15.934 to 16.278 ms, a 2.2% slowdown. Declared
bindings were within 0.2% on that repeat. In a separate 12-level
traversal run with 31 trials, inferred fold went from 6.103 to
5.861 ms and declared fold from 6.300 to 6.148 ms.

We also ran eight generated executables on larger inputs. Outputs
matched between revisions. These are median process times in ms over
20 shuffled trials after two warmups, including startup.

| Program | Input | Before | After |
|---|---:|---:|---:|
| matmul | 240 | 17.302 | 17.608 |
| local-laplacian | 192 | 40.372 | 39.614 |
| nl-means | 96 | 32.480 | 32.295 |
| regex-nfa | 2000 | 18.630 | 15.406 |
| jacobi-2d | 70 | 12.262 | 12.552 |
| raytrace | 192 | 29.934 | 30.801 |
| graph | 20000 | 23.285 | 24.122 |
| dijkstra | 20000 | 28.219 | 28.622 |

## Splitting long functions

We compared `3be65d0e6` with `5aa4d5103` on Linux x86-64 using Rust
1.99.1, locked release builds and benchmarks `88f7d1b`.

Clippy counted 599 lines in `sequence_call` and gave it a cognitive
complexity of 166. The checker now separates list operations, loop
setup, fusion and loop exits. The native compiler and library build
scripts dropped eight module-wide lint exceptions. The three length
exceptions in the test verifier still cover individual functions.
Workspace formatting passed. Clippy passed with warnings denied on
all targets of `faun-tiny` and `faun-syntax` in both dev and release.

The cost was 638 extra physical lines, from 13,400 to 14,038, including
assembly, tests in the core and build machinery. The release binary
grew from 2,570,184 to 2,601,192 bytes.

Across 81 benchmark roots, 500 generated programs, 51 Tiny cases and
219 examples, both compilers accepted the same 559 inputs and produced
identical executables. All 34 supported benchmarks matched stock on
609 checks. Renaming 86 library methods and rebuilding still gave
identical executables for all 34. Syntax results matched on 404 files.
All 75 release tests passed and the verifier checked the 34 roots and
473 generated programs. As before, of 500 programs from seed 1000,
464 matched stock, Tiny rejected 27 and stock alone rejected nine.

We shuffled compiler order on one logical CPU, starting a fresh process
for each build. Across 61 trials per compiler and benchmark, the median
of the 34 program medians went from 1.361 to 1.333 ms. The median
per-program ratio was 0.984 for wall time and 0.998 for CPU time.

For 13 levels and 41 trials per compiler in `throughput.py`, median
wall time rose 1.2% by paired ratio. Times are in milliseconds and
rates count physical lines including signatures.

| Workload | Before | After | After, thousands of lines/s |
|---|---:|---:|---:|
| scalar inferred | 12.383 | 12.007 | 682 |
| scalar declared | 12.117 | 12.229 | 1340 |
| tree inferred | 13.970 | 14.274 | 1148 |
| tree declared | 15.085 | 15.307 | 1606 |
| apply inferred | 23.501 | 24.247 | 676 |
| apply declared | 24.121 | 24.056 | 1022 |
| bindings inferred | 17.332 | 17.955 | 456 |
| bindings declared | 20.991 | 21.504 | 762 |
| lambdas inferred | 17.224 | 16.439 | 498 |
| lambdas declared | 17.180 | 15.830 | 1035 |

At 12 levels in 31 trials the repeated fold took 8.017 ms against
7.902 ms before with inference, and 8.901 against 8.605 ms with
signatures. An earlier run overlapped Rust builds and showed a 1.3%
increase across the ten generated workloads. The table uses the run
after those builds finished.

## Trees in locals, callbacks and pairs

The compiler now counts references to every value of the recursive type.
At `2ceabf622` it counted only parameters and matched fields. A tree that
one path didn't use crashed the program, and many uses of a tree in a local
were rejected. We compared the two on Linux x86-64 with Rust 1.99.1,
release builds and benchmarks `88f7d1b`.

`fuzz.py` can now use trees anywhere. Of 218 random programs with a tree,
the earlier compiler rejected 194 and the new one rejects 2. We ran
1,200 programs from seeds 300000 and 310000, and none printed a different
result from stock.

We built each benchmark 120 times and the matching functions 60 times per
compiler, in random order on one logical CPU. The table reports medians in
milliseconds.

| Input | Before | After | Median ratio |
|---|---:|---:|---:|
| 34 benchmark programs | 1.143 | 1.144 | 1.001 |
| 2,047 functions that match a tree | 3.573 | 3.622 | 1.014 |

Callgrind counted 1.0% more compiler instructions on the matching functions
and 1.2% more on Binary Trees. Dijkstra, which has no tree, took 0.2% fewer.

## Keeping ordinary functions out of the syntax tree

We compared `d3a2413eb` and `b102bb14b`. A leading constant or record
declaration often used to send every function in a file through the tree
parser. Now the parser can handle that declaration and skip the next
function. The checker reads its body directly into SSA when called.
The grammar still checks the syntax of unused bodies.

We counted definitions between indexing and checking in a separate
build. Each count includes constants and methods and excludes lambdas.
The last row counts tokens in the deferred ranges, starting at the
function name. The denominator includes signatures and declarations.

| Across the 34 native roots | Before | Now |
|---|---:|---:|
| Roots with at least one deferred body | 7 | 34 |
| Definitions deferred out of 271 | 25 | 170 |
| Tokens in deferred bodies out of 23,040 | 1,675 | 14,020 |

Of the remaining 101 definitions, 39 were constants. Sixteen contained
early returns and ten more used `is`. Early returns alone account for
1,981 tokens. The parser checks where a return is allowed.

### Cold compilation

Locked release builds used Rust 1.99.1 on Linux x86-64, benchmarks
`88f7d1b` and stock main `8035d5461`. Each build starts a fresh process
on CPU 0 with an empty cache and a fresh output path. Compiler order
is shuffled and we exclude one warm-up. Filesystem pages can be warm.

On the 34 roots with 61 trials, the median of the per-program medians
went from 1.139 to 1.133 ms. The median of paired time ratios was
0.997 for wall time and 0.999 for CPU time. Peak compiler RSS was
2,194 and 2,192 KiB. These differences are small.

A separate 41-trial run with `TINY_TIME=1` isolates work inside the
compiler. Summing per-root medians, lexing and indexing fell from
2.191 to 1.772 ms (19.1%). The time from finishing the source read to
finishing the executable in memory fell from 5.270 to 4.834 ms (8.3%).
The savings average about 13 microseconds per build.

In a separate seven-trial comparison on the same 34 roots, stock
took 41.60 ms and Tiny 1.43 ms by the median of program medians.
Tiny supports a subset of Faun. At the programs' check sizes the
median paired execution time ratio was 3.60 in stock's favor over
three timed runs. These small inputs include process startup.

The generated workloads use 13 levels and 41 trials per compiler. Rates
count physical lines including signatures. The two columns of times
give median wall milliseconds.

| Workload | Before | Now | Now, thousands of lines/s |
|---|---:|---:|---:|
| scalar inferred | 12.279 | 11.571 | 708 |
| scalar declared | 11.985 | 11.413 | 1436 |
| tree inferred | 13.462 | 13.763 | 1190 |
| tree declared | 14.530 | 14.306 | 1718 |
| apply inferred | 22.148 | 20.772 | 789 |
| apply declared | 21.532 | 21.649 | 1135 |
| bindings inferred | 18.438 | 17.232 | 475 |
| bindings declared | 17.235 | 17.327 | 945 |
| lambdas inferred | 17.170 | 13.955 | 587 |
| lambdas declared | 14.821 | 14.705 | 1114 |

The median of the ten paired ratios was 0.968. Inferred lambdas showed
the largest gain, with peak RSS down from 9,976 to 7,616 KiB. Inferred
trees took 2.2% longer. The callback differences varied between runs.
In another 23 trials the inferred apply case took 2.4% longer.
In 31 trials at 12 levels the inferred repeated fold took 7.05 ms
against 8.07 ms before. With signatures it took 6.90 against 6.70 ms.

Five cases reached one million lines per second. Excluding signatures
only the two tree cases did. The declared scalar workload processed
718,000 body lines per second. Inferred bindings reached 475,000.

The new `--arity` option supplies extra parameters to each function
and passes a literal for each one. On declared scalar functions with
two parameters, the median time spent lexing and indexing fell from
5.946 to 2.866 ms. With four parameters it fell from 8.550 to 4.419 ms.
These are separate 31-trial samples of the index phase. Times for
checking and emission stayed within 2% in both cases. This is where
handling flat signatures in the head scan helps most.

### Which types keep a body alive

In [late_integer.fn](tests/programs/basics/late_integer.fn) a call in a later branch
constrains an earlier subtraction to `Int`. The previous compiler
chose `Nat` too soon and rejected the program. Stock and Tiny now
both exit with status 4. We removed the function number that tried to
predict the last use of each type variable. If the caller has to wait,
the checker follows one chain of new calls before resuming queue order.

The first implementation held on to a whole function if arithmetic
and an unrelated open integer parameter appeared together. The builder
now records the values used by arithmetic in one machine word. Here
are medians from 19 interleaved trials on inferred scalar functions
with two arguments. The additional parameter takes the literal `1`.

| Revision | Cold ms | Peak KiB |
|---|---:|---:|
| Starting revision | 13.93 | 8,660 |
| Before the mask, `3876565d9` | 16.00 | 10,220 |
| With the mask | 12.34 | 6,828 |

```sh
python3 tiny/throughput.py "$before" /tmp/two.csv --baseline "$intermediate" --baseline "$after" --arity 2 --cpu 0 --runs 19
```

### Correctness and size

The same 34 of 81 unchanged roots compiled and their executables
matched the starting revision byte for byte. All 609 output checks
against stock passed. Renaming 86 library methods preserved all 34
images. The syntax results matched on 404 files. All 75 release
tests passed. A separate test applied single-token edits to the native
roots and checked that Tiny rejected syntax errors caught by the full
parser. The final record change repeated that test on the three roots
whose deferred ranges changed.

Of 500 generated programs from seed 1000, 464 matched stock on five
inputs each. Tiny rejected 27 and accepted nine that stock rejected,
as before. The verifier passed on 473 generated programs and 34 real
ones. Function emission order can change on the generated programs.

The native compiler went from 13,387 to 13,380 physical lines, including
tests in the core, assembly and build machinery. The shared syntax crate
grew by two lines. The release binary shrank from 2,579,216 to 2,572,232
bytes.

## Recognizing traversals at the clause boundary

We compared `2ceabf624` with `1382a8706`. The earlier compiler tried
three rules at a call to a function with a pattern in its first head.
How often did a source definition resemble a library traversal?

A separate instrumented build grouped clauses by file, enclosing type
and function name across 404 files. We counted functions and methods
with bodies, excluding lambdas. Each column narrows the previous one.
The penultimate column requires both clauses to have the right token
count for the same rule.

| Sources | Definitions | Pattern head | Two clauses | Total length | Both lengths | Match |
|---|---:|---:|---:|---:|---:|---:|
| Examples | 2,186 | 227 | 139 | 9 | 2 | 0 |
| Benchmarks | 700 | 45 | 32 | 1 | 0 | 0 |
| Library | 2,567 | 331 | 207 | 19 | 4 | 3 |

For the 34 native roots, the earlier compiler reached 253 of 271 named
definitions, including constants. It tried the matcher 31 times for 15
distinct user definitions. All failed the length check. In the same
builds, 106 successful library lookups returned a map, filter or fold.
Lookup counts include lookahead.

We tried storing the operation at indexing time, changing the scan of
list patterns, and combining the two. A single list pattern used to
send the whole file through the syntax parser. Keeping unrelated bodies
deferred accounted for most of the improvement. In a four-way test with
31 trials, a 4,096-line scalar program plus one unused fold took 8.15 ms
before, 8.26 ms with the tag alone, 6.84 ms with the changed scan alone
and 6.75 ms with both. The tag fits in the original 20-byte definition
and shares the structural check across calls. There is no new lookup
table or allocation per definition.

### Cold builds

We used locked release builds with Rust 1.99.1 on Linux x86-64, benchmarks
`88f7d1b` and stock main `8035d5461`. Each timed build starts a process
on CPU 0 with an empty cache and a fresh output path. Compiler order is
shuffled. The filesystem can be warm. Times exclude one warm-up.

On the 34 native roots with 61 trials per compiler, the median of the
per-program medians moved from 1.051 to 1.059 ms. The median of the
paired time ratios was 0.994 for wall time and 1.002 for CPU time.
The small differences run in both directions. Peak compiler RSS went
from 2,176 to 2,170 KiB.

On the ten existing workloads in `tiny/throughput.py`, the median of
the time ratios was 1.017 over 41 trials per case. Declared scalar took
12.13 ms against 11.31 ms, while inferred callbacks took 19.37 ms
against 20.67 ms. Cold rates ranged from 488,000 to 1,857,000 physical
lines per second, counting signatures. A separate 31-trial run gave a
median ratio of 0.997. That run included a third build with the traversal
call path marked cold. Its ratio was 1.005, so we left out the hint.

The new workloads in `throughput.py` use 51 trials and
12 levels. Times below are milliseconds. The first pair isolates one
unused two-clause definition.
The second pair calls the same function at 2,048 leaves. Exchanging
the callback arguments preserves both clause lengths and changes the
expected exit status. Declared means the callers have signatures.

| 4,096-line tree and variations | Inferred before | Inferred now | Declared before | Declared now |
|---|---:|---:|---:|---:|
| Scalar only | 6.486 | 6.542 | 5.734 | 5.815 |
| Unused fold | 8.030 | 6.574 | 7.815 | 6.072 |
| Repeated fold | 8.193 | 7.282 | 8.214 | 6.301 |
| Reversed arguments | 7.196 | 5.891 | 7.466 | 5.488 |

```sh
python3 tiny/throughput.py "$before" /tmp/fold.csv --baseline "$after" --traversals --levels 12 --runs 51 --cpu 0
```

### Correctness and size

All 34 of 81 unchanged benchmark roots gave the same native images and
passed 609 checks against stock. Renaming 86 library methods preserved
the 34 images. All 34 comparisons of local and library traversals passed,
including an empty fold. Syntax output was unchanged across 404 files.
All 74 Rust tests passed, including token edits to a local map.

Of 500 generated programs from seed 1000, 464 matched stock, 27 were
unsupported and 9 compiled only in Tiny. All 473 native images matched
the baseline and passed the verifier. The compiler grew from 13,369
to 13,387 physical lines and from 2,578,376 to 2,579,216 bytes.

## User-defined list loops

At `4f8a6fd7a`, the traversal suite compares 16 pairs of
programs twice, with generic signatures and with inferred types. All 32
pairs produce byte-identical executables. Each runs on seven inputs against
stock. At `454f61768` we tested the first nine pairs in both
modes. None of the 18 matched byte for byte. Both spellings computed
the right answers.

The unchanged benchmarks still give **34 of 81** native builds and **609**
matching outputs. All 34 executables match the previous revision byte for
byte. Renaming 86 library methods also preserved all 34 images. Syntax
results matched across 404 files. The locked release tests passed 74 cases.
The SSA verifier checked the 34 benchmarks and 473 generated programs.
Of 500 random programs starting at seed 1000, 464 ran like stock, 27 were
unsupported and 9 compiled only in Tiny. The baseline accepted the same
nine. Tiny now accepts one more valid program, seed 1455.

### Cost of a local map

We timed a fresh process nine times on one CPU with `n = 4000`.

```faun
change : (List(a), a -> b) -> List(b)
change([], _) -> []
change([x, *xs], g) -> [g(x), *change(xs, g)]

total(n) -> change(List.range(n), |x| x + 1).sum()
```

The timed program put the expression in `main!`, binding the range to
`xs` first. All versions printed 8002000. The recursive version made a
copy for each tail. Its three functions took 69.04 ms and reached 137.4 MiB
peak RSS. Both spellings now emit the same single function. The local
version took 0.164 ms and the library version 0.154 ms. The kernel reported
zero peak KiB for both short runs, below the resolution of this measurement.

### Cold compilation

Linux x86-64, Rust 1.99.1, locked release builds, benchmarks `88f7d1b`
and stock main `8035d5461`. Each trial starts a fresh process on CPU 0 with
a new output path and empty cache. Compiler order is shuffled and one
warm-up is discarded. Filesystem pages may be warm.

Across 34 programs and 61 trials per compiler, the median of per-program
medians went from **1.175 to 1.153 ms**. The median of the paired wall
time ratios was 0.993 and the CPU time ratio was 0.995. Peak compiler RSS
went from 2,164 to 2,176 KiB. In a separate
nine-trial comparison on the same 34 programs, stock took 41.616 ms and
Tiny took 1.389 ms. Stock supports much more of the language.

The generated programs exposed an earlier bug. `U8.wrap` required a
forward call to return `Nat` even when its body gave `Int`. For this
comparison alone, the baseline includes the integer constraint fix from
`eea0e7cd4`. The inferred and declared programs can emit functions in
different orders as types become known. The harness checks exit codes
and equal image sizes across annotations and identical bytes on every
repeat of the same source.

We ran `tiny/throughput.py` for 41 trials per case. Times are wall
milliseconds. Rates count physical lines including signatures.

| Workload | Inferred before | Inferred now | Declared before | Declared now | Now, kLOC/s inferred / declared |
|---|---:|---:|---:|---:|---:|
| Scalar | 11.307 | 10.929 | 11.634 | 11.061 | 750 / 1,481 |
| Tree | 12.724 | 12.285 | 14.173 | 13.514 | 1,334 / 1,818 |
| Callbacks | 18.036 | 18.051 | 20.393 | 20.076 | 908 / 1,224 |
| Bindings | 17.491 | 16.853 | 16.035 | 15.577 | 486 / 1,052 |
| Lambdas | 14.698 | 14.648 | 12.764 | 12.801 | 559 / 1,280 |

The median of the ten ratios fell by 3.1% for wall time and 2.9% for CPU
time. A separate 25-trial comparison included the intermediate compiler
at `07d2dfc51`. Its median wall time ratio was 1.012 against the fixed
baseline. Skipping type variable lookups for concrete types and avoiding
unification of integer literals with known integers brought it to 0.990.

Physical lines rose from **13,341 to 13,369** including assembly, the
verifier and build machinery. The exact integer merge had already put the
branch over the 11,000 line goal. The release compiler shrank from
2,582,744 to 2,578,376 bytes. The matcher works on tokens with five
binding slots. It recognizes the two-clause forms described in
[the core notes](CORE.md#library-facts-and-user-definitions). Equivalent
algorithms with different recursion still pay for ordinary list tails.

## Integers of any size

At `855a64d2`, `Int` and `Nat` wrapped at 64 bits. Now they match stock at
any size. We compared that revision with this change on Linux x86-64 with
Rust 1.99.1 and benchmarks `88f7d1b`.

To measure builds, we ran two static `tiny` profile compilers 100 times on
each of the 34 programs, in alternating order on one logical CPU, and added
up the medians per program. The total fell from 29.65 to 28.91 ms, and from
29.93 to 29.19 ms in a second run. Callgrind counted 1.6% fewer instructions
as a geometric mean. Library definitions are now found in a hash table
instead of by binary search, which saves more than exact numbers cost.

To measure the generated programs, we ran each one on its check input for
1.2 seconds in alternating order and compared the fastest times. The
geometric mean of the ratios was 1.014. These changed by more than 5%:

| Program | Time after / before |
|---|---:|
| Shortest Path | 1.17 |
| Bilateral grid | 1.10 |
| Binary Trees | 1.07 |
| Matmul | 1.07 |
| Varint | 1.07 |
| Blur | 0.85 |

The inner loop of Matmul reads the element at `k * n + j`. Testing both the
product and the sum for the range of small numbers made it 1.31 times as
slow. An index of 2^61 or more is past the end of any list, so the loop now
only tests the product for overflow. This took NL-means from 1.20 to 1.02.
Bilateral grid subtracts to find its index, and still tests each step.
Shortest Path finishes in 0.26 ms, most of it startup.

Each executable grew by about 3 KB, mostly the routines for large numbers.
The release compiler grew from 2,510,480 to 2,582,704 bytes, and its source
to **13,341 physical lines**, including 891 lines of assembly.

## Simplification and four more native programs

The starting point was `050a50e4b`. The simplification pass through
`f96608309` removed **537 net lines**. It kept the 30 programs and all
547 output checks. At `529a488a4` the compiler supports **34 of 81**
unchanged programs. Coverage work and further simplification together
used 213 of the lines we saved.

| Revision | Physical lines | Native roots |
|---|---:|---:|
| `050a50e4b` | 11,323 | 30 |
| `f96608309` | 10,786 | 30 |
| `529a488a4` | 10,999 | 34 |

The count includes the test verifier, assembly and library build code.

```sh
git ls-files tiny/src/core tiny/src/header.rs tiny/build.rs tiny/catalogue.rs tiny/intrinsics.rs | xargs wc -l
```

The library rules now define the operation names. Runtime routines and
their verifier signatures share a table. The verifier checks the forward
edges in block order and checks each back edge against the definitions
that reached its header. Code generation decides on a frame before
writing any code. A self call in tail position uses the same jump as
other tail calls. The compiler no longer reads a small helper's body
again at a call in a loop.

### Cold builds

We used locked release builds on Linux x86-64 with Rust 1.99.1,
benchmarks `88f7d1b` and stock main `8035d5461`. Each measurement starts
a process on one logical CPU with a fresh output path and an empty
compiler cache. The filesystem can be warm. We shuffled compiler order,
discarded a warm-up and took the median time per program. The table
reports the median of those medians. The two rows come from separate
runs with different program sets.

| Programs | Trials | Earlier compiler | Earlier ms | Tiny ms |
|---|---:|---|---:|---:|
| Original 30 | 51 | `050a50e4b` | 1.061 | 1.037 |
| All 34 | 9 | Stock main | 38.688 | 1.260 |

On the original 30, the median of the individual time ratios was 0.981.
Median compiler peak RSS rose from 2,124 to 2,174 KiB. The total size of
the emitted programs fell from 161,056 to 160,646 bytes. The release
compiler itself went from 2,512,696 to 2,510,504 bytes.

For generated programs we ran `tiny/throughput.py` with each workload
on CPU 0, 41 trials per case. These are wall times in milliseconds.
Rates count physical lines including signatures.

| Workload | Inferred before | Inferred now | Declared before | Declared now | Now, kLOC/s inferred / declared |
|---|---:|---:|---:|---:|---:|
| Scalar | 8.118 | 7.798 | 7.952 | 8.108 | 1,051 / 2,021 |
| Tree | 10.999 | 11.845 | 12.011 | 12.512 | 1,383 / 1,964 |
| Callbacks | 14.573 | 14.747 | 16.267 | 16.210 | 1,111 / 1,516 |
| Bindings | 11.090 | 11.137 | 11.310 | 11.758 | 736 / 1,393 |
| Lambdas | 7.673 | 8.074 | 10.184 | 10.350 | 1,015 / 1,583 |

The median of the ten time ratios rose by 1.8% for wall time and 1.5%
for CPU time. At the end of the first simplification pass the same
comparison took 5.4% longer in a separate run with 31 trials. The
generated inputs still show a cost, particularly trees and lambdas.

### Coverage and limits

All 404 syntax results matched the previous run. All 34 native roots
passed the verifier and 609 output comparisons with stock, including
each saved check answer. Of 500 generated sources starting at seed
1000, 483 compiled, verified and matched stock. Tiny rejected 17.
Register and calling convention tests matched stock on 292 programs
with 17 inputs each. Renaming 86 library methods left all 34 images
byte for byte identical.

* Fannkuch Redux uses list splitting, reversal and a literal head after
  an empty clause. The harness checks through eight and also checks
  `+007`. Nine matched separately.
* Histogram carries a nested tuple through a loop and returns three
  scalars of the same type.
* LZ77 compares byte lists and can extend a private buffer. Its input
  and output can cross a call with different ownership.
* Regex NFA matches scalar payloads and stops a fallible fold at the
  first error. Scalar tuple folds can release temporaries at each step.

A separate run used a 2 GiB address space limit per process. Each
output below matched stock. Times are seconds for a single execution.
Histogram and Regex NFA reached their full sizes. Fannkuch Redux and
LZ77 still retain too much temporary storage to assume their full sizes
will fit. Each list element, even a byte, occupies a machine word.

| Program | Input | Stock s | Tiny s | Tiny peak KiB |
|---|---:|---:|---:|---:|
| Fannkuch Redux | 8 | 0.006 | 0.297 | 105,344 |
| Fannkuch Redux | 9 | 0.044 | 3.700 | 1,097,856 |
| LZ77 | 15 MiB | 0.053 | 1.542 | 946,668 |
| Histogram | 250 | 1.254 | 8.768 | 14,412 |
| Regex NFA | 1,000,000 | 1.509 | 9.626 | 6,732 |

Of the 47 remaining failures, nine first stop at a stdin operation,
seven at a signature and six at an import or package path. These are
first errors. Later code in the same programs can need more features.
Suffix Array needs a type for integer lists carried through a fold.
Treating every word list as a list of unsigned 32-bit values would also
accept incompatible arguments, so the checker still rejects that case.

## Registers for values that loops compute

The back end that assigns registers in one backward walk gave registers to
every value that a loop reads from outside before it reached the loop's
own values. In NL-means the counter and index of the inner loop ended up
on the stack. We now keep eight registers of each class for the loop's
values. We also pass arguments of a recursive jump in the registers where
the function starts, which removes copies from each step.

We compared `87dd03e5` with this change on Linux x86-64. Callgrind counted
instructions for 30 benchmarks at their `check` sizes. Their geometric mean
fell to **0.959**. The largest increase was 1.4%, in Sudoku.

Alignment alone changes the time of a small loop by several percent. We
moved each program's code by 0 to 56 bytes in steps of 8, took the fastest
run at each offset and averaged those eight times.

| Program | Instructions | Time |
|---|---:|---:|
| NL-means | 0.735 | 0.41 |
| Matmul | 0.724 | 0.61 |
| Local Laplacian | 0.932 | 0.77 |
| Bilateral grid | 0.969 | 0.88 |
| Quicksort | 0.964 | 1.01 |
| Sudoku | 1.014 | 1.01 |

Quicksort still takes 1.09 times as long as with the back end before
`19c5af805`, although it runs slightly fewer instructions.

Compiling the 30 programs takes 0.35% more instructions. A function that
needs a frame now starts over at once instead of after a full walk, which
pays for most of the additional double writes.

## Ownership of nested lists and records

Dijkstra and Graph both matched stock at one million vertices. Between
`f57f5d55c` and `47c177b6c` the compiler grew from 10,400 to **10,865
physical lines** by the count below. The locked release binary grew
from 2,493,688 to 2,511,928 bytes.

### Running unchanged programs

These are medians of seven runs on one logical CPU after a warm-up.
Times include startup. RSS is the Linux peak for the generated program.
Small RSS measurements have coarse resolution.

| Program | Vertices | Earlier ms | New ms | Stock ms | Earlier KiB | New KiB |
|---|---:|---:|---:|---:|---:|---:|
| Dijkstra | 1,000 | 93.370 | 1.150 | 0.424 | 113,408 | 512 |
| Dijkstra | 2,000 | 319.478 | 2.094 | 0.678 | 397,936 | 1,152 |
| Graph | 1,000 | 163.505 | 1.335 | 0.394 | 896 | 256 |
| Graph | 2,000 | 543.188 | 2.161 | 0.787 | 1,792 | 640 |

For the full input we timed one run after a warm-up. Dijkstra took
3.269 s and 594,956 KiB. Stock took 0.508 s and 70,088 KiB. Graph took
3.480 s and 337,872 KiB. Stock took 1.148 s and 175,412 KiB.
We ran the earlier tiny compiler only on smaller inputs.

Separate instrumented builds counted payload bytes at `copy_list`, at
the capacity increase in `append` and at the word copies in `slice` and
`sublist`. The counters exclude headers, new elements and operations
such as flattening. Each row uses 1,000 vertices.

| Program | List copies, earlier → new | Bytes copied | Growth bytes | Slice bytes |
|---|---:|---:|---:|---:|
| Dijkstra | 20,387 → 2 | 99,884,424 → 8,008 | 4,304 → 4,664 | 7,285,184 → 48,000 |
| Graph | 48,021 → 26 | 295,482,600 → 208,000 | 15,696 → 22,784 | 0 → 0 |

Dijkstra first reused the heap during a sift. This alone cut peak RSS
to 22,528 KiB. Transferring the record fields and trimming the heap
prefix brought it to 7,168 KiB. Reading the length before appending
removed the last repeated heap copy. Allocating a lookup's fallback
record only on a miss brought RSS to 640 KiB. Checking new allocations
before tracing the whole heap cut the time at 5,000 vertices from
255 ms before the fallback and tracing changes to 6.5 ms afterwards.

Graph copied 32,455,280 bytes through `copy_list` after the two lists
in the search fold could move together. Reusing the adjacency table and
its rows removed most of the rest. At 100,000 vertices, sharing slab
pools by size cut peak RSS from 90,980 to 79,132 KiB. Reclaiming each
search's temporary allocations after printing cut it to 32,116 KiB in
a separate trial.

Dijkstra still uses one allocation per edge record and copies the
outgoing slice. Graph still materializes the flattened neighbours and
copies the visited list on entry to each frontier fold. A growing row
can leave its old allocation alive until an enclosing checkpoint.

### Cold compilation and checks

Linux x86-64, Rust 1.99.1, stock `8035d5461`, benchmarks `88f7d1b`.
We shuffled fresh single-threaded compiler processes on one logical CPU,
using a new output per trial and warm OS pages. We discarded one trial
per input and timed 41. Across the same 30 roots the median of the
per-root wall medians went from **0.989 to 0.977 ms**. Median CPU time
went from 0.931 to 0.910 ms and compiler RSS from 2,140 to 2,180 KiB.

Across ten generated inputs in `tiny/throughput.py`, the median ratio
of new to earlier wall time was 0.9995. The CPU time ratio was 1.0006.
Checking every call for record arguments had cost about 1–4% in earlier
trials. We skip that work for packages without records.

| Generated input | Inferred ms, earlier → new | Declared ms, earlier → new |
|---|---:|---:|
| Scalar | 7.209 → 7.111 | 8.076 → 8.044 |
| Tree | 10.703 → 10.873 | 10.394 → 10.712 |
| Apply | 12.815 → 12.789 | 14.410 → 14.676 |
| Bindings | 9.861 → 9.809 | 10.571 → 10.489 |
| Lambdas | 7.626 → 7.633 | 8.486 → 8.497 |

Native coverage stayed at **30/81** with 547 matching outputs. All
72 release tests passed. The verifier checked 47 local programs and
30 roots. The new ownership suite matched stock on 24 programs with
nine inputs each. Register stress tests matched on 292 programs with
17 inputs each. Parser counts stayed identical on 404 files. Renaming
82 library methods preserved the 30 benchmark images.

## Multiple record layouts and nested lists

From `19c5af805` to `2263b9245`, native coverage grew from **20 to 30
of 81** unchanged roots. Camera Pipe and Dijkstra now pass, as do
Bedcov, Binary Trees, Conjugate Gradient, Graph, Local Laplacian,
N-body, Raytrace and Union-find. The default benchmark run compared
547 outputs against stock, including the saved check answers. We did
not run full inputs. The parser gave identical counts on 404 files.
Renaming 82 library methods preserved all 30 executable images.
All 72 release tests passed. The verifier checked 47 local programs and
30 benchmark roots. The register and calling convention stress run
matched stock on 292 generated programs with 17 inputs each.

The compiler grew from 9,605 to **10,400 physical lines**. This counts
the files under `tiny/src/core`, including assembly and the verifier,
plus `tiny/src/header.rs`, `tiny/build.rs`, `tiny/catalogue.rs` and
`tiny/intrinsics.rs`. The release binary grew from 2,450,024 to
2,493,688 bytes. The SSA representation still takes one byte per value.

### Cold compilation

Linux x86-64, Rust 1.99.1, locked release builds, stock `8035d5461`,
benchmarks `88f7d1b`. Each trial shuffled fresh processes on one logical
CPU. Each build wrote a new output and stock got an empty cache directory.
We discarded a warm-up trial per input. The OS page cache stayed warm.
The table gives the median of per-program medians. Compare within a row.

| Unchanged roots | Trials per root | Earlier compiler | New compiler | Stock |
|---|---:|---:|---:|---:|
| Original 20 | 41 | 1.022 ms | 0.971 ms | |
| All 30 | 7 | | 1.115 ms | 33.073 ms |

On the original 20, median compiler CPU time went from 0.955 to
0.888 ms and peak RSS from 2,008 to 2,104 KiB. The differences are
small enough that process startup and machine load matter.

We ran `tiny/throughput.py` with 31 trials of each generated input.
Rates count physical source lines, including signatures when present.
The median wall time ratio over the ten cases was 0.973.

| Workload | Types | Earlier ms | New ms | New million lines/s |
|---|---|---:|---:|---:|
| Scalar | inferred | 6.856 | 6.801 | 1.20 |
| Scalar | declared | 7.758 | 7.650 | 2.14 |
| Tree | inferred | 9.917 | 9.537 | 1.72 |
| Tree | declared | 10.593 | 10.703 | 2.30 |
| Apply | inferred | 12.732 | 12.556 | 1.30 |
| Apply | declared | 14.098 | 13.563 | 1.81 |
| Bindings | inferred | 10.405 | 10.033 | 0.82 |
| Bindings | declared | 11.132 | 10.776 | 1.52 |
| Lambdas | inferred | 7.767 | 7.596 | 1.08 |
| Lambdas | declared | 9.490 | 9.092 | 1.80 |

We tried omitting concrete types from the union-find array. This saved
about a kilobyte at startup but required translating variable indices.
Over 15 trials the median generated time ratio was 1.017. We kept
direct indexing.

### Runtime costs

Dijkstra took 93.9 ms on the check input, Graph 138.4 ms and Camera Pipe
2.25 ms. Stock took 0.32, 0.42 and 0.30 ms respectively. These are
medians of three timed runs including startup. Copies of nested lists
and traversals of live aggregates at fold checkpoints remain expensive.
Separate slab pools per record size reduced peak RSS for Dijkstra at
1,000 nodes from about 117 to 111 MiB in a separate check. Boolean lists
now pay for a full machine word per element in exchange for using the
same update and ownership logic as other lists.

## Writing code during register allocation

We compared `13de4fe2c` with a back end that assigns registers and writes
machine code in one backward walk. Both used the `tiny` profile and
static linking on Linux x86-64. We counted compiler instructions with
Callgrind and took wall times from 60 alternating compiles on one CPU.
The wall column is the ratio of the 10th percentiles.

| Generated input | Instructions | Wall time | Output bytes |
|---|---:|---:|---:|
| Scalar | 0.956 | 0.951 | 0.949 |
| Named callbacks | 0.979 | 0.988 | 1.000 |
| Capturing lambdas | 0.965 | 0.970 | 1.000 |
| Tree | 0.942 | 0.933 | 0.941 |

On ten benchmark programs instruction counts changed by between -0.7%
and 0.8%, except for Matmul. It takes 3.5% more because it runs out of
registers and is written twice. Output sizes changed by between -1.2%
and 0.3%.

The geometric mean of execution time over nine programs was 0.982 of the
old back end's. Jacobi 2D took 0.87 and Quicksort 1.09. Each program ran
25 times per compiler and we kept the fastest.

The back end grew from 1,412 to 1,634 physical lines and the compiler
from 2,634,240 to 2,644,864 bytes.

## Deferred results and floating-point comparisons

At `dd22c04fe` all **20 of 81** native roots still pass the 368 output
comparisons with stock. The verifier checked 47 local programs, the 20
roots and 325 additional programs from the differential tests. The full
parser gave the same token and item counts on 404 files.

A caller could record a result as `Int` before the callee supplied its
type. Adding an `F64` signature could then change the result of comparing
negative and positive zero. We now wait for the result type and use
Faun's total order for doubles. All six comparisons matched stock on
every pair of eight inputs, both as branches and as Boolean values.
The inputs were two finite nonzero numbers, both zeros, both infinities
and two NaNs with opposite signs.

We compared locked release builds of `8e7f196d0` and `dd22c04fe` on Linux
x86-64 with Rust 1.99.1, benchmarks `88f7d1bce` and stock `8035d5461`.
Each trial shuffled fresh compiler processes on one logical CPU with
a warm OS page cache. We discarded one warm-up trial per input.

For the 20 unchanged roots we kept 61 trials each. The median of
program medians rose from **0.928 to 0.936 ms**. The pooled median
over 1,220 builds per compiler fell from 0.958 to 0.951 ms. These
small differences went in opposite directions.

On the ten generated workloads in `throughput.py` we
kept 41 trials each. The median ratio of new to old wall time was
0.991. Inferred trees took 5.1% longer and declared named callbacks
took 3.8% less time. Throughput ranged from 728 thousand to 1.95
million physical lines per second including signature lines.

A separate 12,288-line input puts more pressure on deferred results.
A binary tree of 4,095 functions adds up 4,096 leaves. Each leaf compares
two calls to its own unannotated function returning a double. We took
the median of 31 trials.

| Revision | Cold ms | Peak KiB |
|---|---:|---:|
| Starting compiler, incorrect SSA types | 11.122 | 6,592 |
| Keep all waiting callers until the end (`135b0bfdc`) | 13.073 | 9,796 |
| Check new callees first and reuse a buffer | 11.852 | 6,576 |

This recovered the extra memory on that input. Long dependency chains
can still keep several SSA bodies live. The core grew from 9,126 to
9,205 physical lines, including 44 added lines in the test verifier.
The release compiler grew from 2,422,064 to 2,425,680 bytes.

## Register allocation and typed SSA

At `6b043bce4` all **20 of 81** previously supported benchmark roots
still compile. The allocator, four-byte types, one-byte layouts and
tuned compiler each passed **368 output comparisons** on unchanged
programs. The syntax results for 404 files matched `825f8aac6`.
We used benchmarks `88f7d1bce`, a separate build of main `8035d5461`
and locked Rust 1.99.1 release builds on Linux x86-64.

### What each change cost

For each input we shuffled the builds, discarded one trial and kept
31 per compiler on one logical CPU. Each compile used a new process
and output directory with a warm OS page cache. The real column gives
the median of the 20 program medians. The pooled column uses all 620
builds per compiler. The generated column gives the median of the ten
ratios of workload medians to the starting compiler. Physical lines
include tests in the core, assembly and build machinery.

| Change | Revision | Real ms | Pooled ms | Generated | Lines | Compiler bytes |
|---|---|---:|---:|---:|---:|---:|
| Starting compiler | `825f8aac6` | 1.027 | 1.044 | 1.000 | 10,132 | 2,552,472 |
| Backward register allocator | `6fdb2b354` | 1.020 | 1.029 | 1.060 | 10,464 | 2,560,648 |
| Four-byte SSA types | `78a424580` | 1.018 | 1.036 | 1.081 | 10,564 | 2,566,560 |
| One-byte layouts | `4d11a4703` | 1.026 | 1.049 | 1.127 | 10,606 | 2,567,976 |
| Resolve before fusion | `24a1830ab` | 1.017 | 1.033 | 1.090 | 10,613 | 2,569,936 |
| Test verifier | `397d56f8a` | 1.017 | 1.033 | 1.090 | 10,722 | 2,569,936 |
| Tuned | `6b043bce4` | 1.018 | 1.026 | 1.063 | 10,743 | 2,570,080 |

The verifier produced a byte-identical release compiler, so the two
rows share the same run. It checks register classes across 48 local
programs and all 20 roots. The port fixes a filtered double sum whose
join had an integer accumulator and a tree builder that fusion could
save with unresolved classes.

The one-byte form saves three bytes per value in the dense array.
Pending values also need an eight-byte entry until the end of the
function. The change alone cost 2.7% on generated sources, comparing
each workload with four-byte types. Median peak RSS ratios barely
changed. The allocator accounted for most of the remaining time.
We cut its temporary value records from 20 to 16 bytes, moved single
arguments directly, shortened lookups within a module and skipped
repeated type checks. The real programs were too small to show a
consistent difference between these builds.

In a separate shuffle with stock, nine trials per root gave **1.162 ms
for tuned tiny, 1.186 ms for the starting compiler and 36.166 ms for
stock**. Each stock build had a fresh cache directory. The 31-fold
speed ratio applies to this subset of the language and benchmark suite.

The median executable shrank from 5,688 to 4,072 bytes. We checked
the first four images per root against the saved answer at check size,
outside the build timer, and required all later tiny images to match
byte for byte. Across three timed runs per program the median ratio of
new to old execution time was 0.86. Matmul fell from 2.99 to 1.87 ms
and Particles from 24.33 to 16.89 ms. Shortest Path went from 0.29 to
0.37 ms. These short runs give only a rough indication of runtime.

### Generated workloads

Run `throughput.py` once with the defaults and once
each with `--callbacks`, `--bindings` and `--lambdas`. We used 31 trials
with the other builds passed as repeated `--baseline` arguments. Each
image ran with its expected exit status. The table shows milliseconds
and thousands of physical lines per second including signature lines.

| Workload | Start | Allocator | Four bytes | One byte | Resolved | Tuned | kLOC/s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Scalar | 7.266 | 7.904 | 7.872 | 8.460 | 8.105 | 7.731 | 1060 |
| Scalar with signatures | 7.988 | 8.506 | 8.545 | 8.977 | 8.922 | 8.640 | 1896 |
| Tree | 10.691 | 11.093 | 11.536 | 11.659 | 11.346 | 11.228 | 1459 |
| Tree with signatures | 11.307 | 11.861 | 12.065 | 12.234 | 12.192 | 11.663 | 2107 |
| Named callbacks | 13.476 | 14.221 | 14.787 | 15.209 | 14.687 | 15.263 | 1073 |
| Named callbacks with signatures | 14.539 | 15.219 | 15.735 | 16.147 | 15.371 | 15.197 | 1617 |
| Local bindings | 10.552 | 10.996 | 11.370 | 12.025 | 11.386 | 11.122 | 737 |
| Local bindings with signatures | 10.750 | 11.541 | 11.474 | 12.486 | 12.041 | 11.809 | 1387 |
| Capturing lambdas | 8.658 | 9.584 | 10.226 | 10.012 | 9.450 | 9.345 | 877 |
| Capturing lambdas with signatures | 9.084 | 9.687 | 10.151 | 10.217 | 9.902 | 9.647 | 1698 |

The largest remaining regression was 13.3% on inferred named callbacks.
The checker still reads a body per specialization and the allocator
visits the code to locate constants before its backward walk. Local
bindings remain the slowest workload per line.

The differential suites also passed with the new allocator. An extra
stress run checked 292 programs on 17 inputs each against stock,
including register spills, pair returns, tail calls and wide arguments.
`lists.py` keeps two of these cases. The stress inputs kept
integer intermediates within one machine word. Squaring 4,294,967,296
as an `Int` still gives zero where stock prints 18,446,744,073,709,551,616.
We did not run the full-size benchmark inputs in this comparison.

## Text, stdin and word operations

At `db4b8e6ad`, **20 of 81 unchanged roots** compiled and passed
368 output comparisons with stock. The previous branch at `7a1c57d5a`
built 13 roots. Four new programs read stdin. Run Length, Edit Distance
and Sudoku transform lines. Shortest Path reads the whole input as bytes.
CRC32, SHA-256 and BLAKE3 use the new word operations and list traversals.

The benchmark checkout was `88f7d1bce`. We used the same separate
stock build from main at `8035d5461`, Rust 1.99.1 and locked release
builds on Linux x86-64. Run `benchmarks.py` with
`--census` to check all roots and with `--runs 9` for the comparisons
and timings. The harness checks each program's saved answer and compares
additional inputs with stock. It generates stdin with the benchmark
repository's own generators. In a separate run, Run Length and Edit
Distance each matched stock at full size on two million lines. We did
not test the other five additions at full size.

### Cold compilation

On the ten programs shared with the recovery, we shuffled the three
compilers for each trial. We discarded one warm-up trial and kept 61
per program. The table gives the median of the ten program medians.
The pooled column takes the median of all 610 builds per compiler.
Each build used a fresh process and output directory on one logical CPU.
The OS page cache stayed warm. Every executable ran outside the build
timer and produced the expected answer.

| Revision | Median ms | Pooled ms | Physical lines | Release bytes |
|---|---:|---:|---:|---:|
| Recovered `0257056c4` | 1.194 | 1.196 | 8,814 | 2,530,736 |
| Previous `7a1c57d5a` | 1.181 | 1.186 | 9,169 | 2,563,592 |
| Current `db4b8e6ad` | 1.075 | 1.068 | 10,132 | 2,552,472 |

The current compiler took 9% less time than the previous branch and
10% less than the recovery. A repeat with another shuffle gave
1.300 ms for the recovery, 1.317 ms for the previous branch and
1.143 ms for the current compiler.

The standalone syntax build no longer
pulls in `libm`. The catalogue stores lookup keys together and indexes
one table of lambda spans. Physical lines grew by 963 using the count
below, including 276 in the host assembly.

Across all 20 roots, nine fresh trials per program gave **1.210 ms
for tiny and 35.694 ms for stock**, taking the median of program
medians. Stock received a fresh cache directory for each build.
The programs ranged from 0.998 to 1.867 ms for tiny and 22.340 to
73.164 ms for stock. Generated code can still be slow. At check size
Sudoku took 52.8 ms to run against 1.3 ms for stock and BLAKE3 took
619 ms against 17.9 ms.

### Generated workloads

`throughput.py` ran the same three builds in shuffled
order for 31 trials. Each row shows median wall milliseconds and the
current rate in thousands of physical lines per second. Pass the
recovered binary as the first `--baseline` and the previous branch as
the second. Run once with no workload switch and once each with
`--callbacks`, `--bindings` and `--lambdas`.

| Workload | Lines | Previous | Recovered | Current | kLOC/s |
|---|---:|---:|---:|---:|---:|
| Scalar | 8,192 | 7.45 | 7.51 | 7.36 | 1,113 |
| Scalar with signatures | 16,383 | 8.35 | 8.12 | 8.10 | 2,022 |
| Tree | 16,385 | 10.96 | 11.50 | 10.97 | 1,494 |
| Tree with signatures | 24,576 | 12.36 | 12.40 | 11.76 | 2,089 |
| Named callbacks | 16,384 | 14.25 | 14.19 | 14.22 | 1,152 |
| Named callbacks with signatures | 24,575 | 16.76 | 15.53 | 15.94 | 1,542 |
| Local bindings | 8,192 | 10.38 | 10.57 | 10.39 | 788 |
| Local bindings with signatures | 16,383 | 11.70 | 12.04 | 11.54 | 1,419 |
| Capturing lambdas | 8,193 | 8.21 | 8.46 | 8.28 | 989 |
| Capturing lambdas with signatures | 16,384 | 9.63 | 9.66 | 9.82 | 1,668 |

Signature lines count toward the rate. Excluding them, the declared
local binding case reached 710 kLOC/s and the declared capturing lambda
case reached 834 kLOC/s. The small-program speedup did not carry over
to every generated workload. Bodies still get read per specialization.

### Correctness and limits

All 70 Rust tests passed. Syntax counts matched on all 404 files.
The separate audit of 181,530 token edits rejected all 160,571 edits
that failed the full parser and emitted the same 4,119 programs as
the previous revision. The semantic, list, recognition, natural,
core, fusion, ADT and text suites passed. The semantic checks also
passed with optional recognition disabled. Renaming 70 library methods
in a private rebuild preserved all 20 images byte for byte. The checks
for changes to method bodies and helper dependencies passed.

Text tests compare stdout, stderr and exit status on raw
bytes, malformed UTF-8, CRLF across buffer boundaries, long lines and
a final line without a newline. One test exposed a wrong answer during
development. Updating an array of three letters changed a string to
`baa` when it should have stayed `aaa`. The ownership pass now treats
both inputs to ASCII conversion as shared because it can return either.

Of the remaining 61 roots, 13 first stop at more host I/O operations,
including `fold_lines!`, `read_text!` and `print_lines!`. Ten stop at
signatures and six at imports. These are first failures. Several
programs also need nested collections, additional record layouts or
more general pattern matching. Bytes still occupy a word each. Folds
that might retain a list of strings can keep temporary arrays alive
until the enclosing checkpoint or process exit.

## Deferred lambdas, numeric lists and record storage

Compared the last verified revision `a2456cd31`, the recovered
`0257056c4` and `87dbebb03` on Linux x86-64 (AMD EPYC 9V74).
Built stock separately on main at `8035d5461`. All four builds used
Rust 1.99.1, the locked release profile and no extra flags. The benchmark
checkout was `88f7d1bce`.

### Checking the recovery

Both starting revisions parsed the same 404 files, compiled the same
10 of 81 unchanged roots and passed all 192 output comparisons. The
Rust suites passed 69 tests on the verified revision and 70 on the
recovery. The recovered compiler also passed its original Python suites.

Two extra stock comparisons exposed different problems.

* The recovery rejected a generic function that returned the callback
  result on both branches. The verified compiler accepted even a branch
  returning an input of the wrong generic type. The checker now follows
  the result through the join and rejects either invalid branch.
* Both revisions returned 11 where stock returned 3. A lambda calling
  a callback parameter captured a global function with the same name.
  The checker now carries the local target and its captures.

A separate run edited tokens in 15 small programs that use callbacks,
loops, nested lambdas and host calls. All three compilers rejected all
160,571 edits rejected by the full parser out of 181,530 edits. The
verified compiler emitted 3,936 images. The recovered and final versions
emitted the same 4,119 cases. During development five recursive sums
stopped compiling when range indices acquired a distinct natural type.
Separate capture variants and a constraint on recursive sums restored
all five. The audit checks acceptance. Execution checks included 220
combinations of callback position, arity and capture count.

### Native coverage and size

The new compiler built **13 of 81** unchanged roots. All 246 comparisons
at check size and on small or malformed arguments passed. Bilateral
Grid (4,096), NL-means (1,536) and Particles (500,000) also matched
stock at full size. The 70 Rust tests and the semantic, list, recognition,
natural, core, fusion and ADT suites passed. Renaming 49 library methods
during a rebuild preserved all 13 images. Changing method bodies and
helper dependencies still invalidated the corresponding recognizers.

| Revision | Core lines | Release bytes |
|---|---:|---:|
| Verified | 8,626 | 2,510,888 |
| Recovered | 8,814 | 2,530,736 |
| New | 9,169 | 2,563,592 |

Physical lines include `tiny/src/core`, its tests and assembly,
`tiny/src/header.rs`, `tiny/build.rs`, `tiny/catalogue.rs` and
`tiny/intrinsics.rs`. Of the 355 new lines since recovery, 160 are in
the host assembly. Shared token and span accessors gained two inline
attributes outside that count. The prototype still supports only a
fraction of the language, so this count cannot establish a production
source reduction.

### Cold builds

Each trial started a new process on one logical CPU, with a fresh
output path and a warm OS page cache. Stock got a fresh cache directory
for every build. Execution and output checks ran outside the compile
timer. The median of the 13 program medians over 15 trials each was
**1.214 ms for tiny and 56.548 ms for stock**. Individual medians
ranged from 1.031 to 1.553 ms for tiny and 22.076 to 79.516 ms for stock.

On just the ten common programs, a separate shuffled comparison gave
1.084, 1.072 and 1.132 ms for verified, recovered and new respectively
over 31 trials. A repeat with 61 trials gave 1.152, 1.108 and 1.156 ms.
The new compiler took 4–6% longer than the recovery in these runs.

The table gives median wall milliseconds for 31 shuffled trials per
generated workload, followed by the new rate in thousands of physical
lines per second. Every emitted program ran and returned the expected
result. To reproduce the comparison, pass `--baseline` twice to
`throughput.py`, first with the recovered compiler and
then the verified one. Run it with `--runs 31` alone and again with
each of `--callbacks`, `--bindings` and `--lambdas`.

| Workload | Lines | Verified | Recovered | New | kLOC/s |
|---|---:|---:|---:|---:|---:|
| Scalar | 8,192 | 7.45 | 7.66 | 7.54 | 1,087 |
| Scalar with signatures | 16,383 | 7.84 | 8.22 | 8.13 | 2,014 |
| Tree | 16,385 | 10.47 | 10.59 | 10.38 | 1,578 |
| Tree with signatures | 24,576 | 11.74 | 11.85 | 11.47 | 2,144 |
| Named callbacks | 16,384 | 14.58 | 12.71 | 13.03 | 1,257 |
| Named callbacks with signatures | 24,575 | 16.27 | 14.42 | 14.54 | 1,690 |
| Local bindings | 8,192 | 11.45 | 11.34 | 11.81 | 694 |
| Local bindings with signatures | 16,383 | 11.10 | 11.30 | 11.16 | 1,468 |
| Capturing lambdas | 8,193 | 11.44 | 8.90 | 8.95 | 915 |
| Capturing lambdas with signatures | 16,384 | 13.78 | 10.06 | 10.13 | 1,618 |

Excluding the added signature lines, the five declared workloads reached
1,007, 1,429, 1,127, 734 and 809 kLOC/s in table order. Most of the
callback improvement over the verified revision was already present
in the recovery. Relative to recovery, the new compiler took 3.3% less
time on declared trees and 4.1% more on inferred local bindings.

### Working sets and remaining costs

* The name table reserves space for deferred definitions. An unresolved
  call stores its target in the displacement and needs a four-byte
  patch position, down from a pair of machine words. List literals reuse
  the argument stack and a flat data buffer. Median peak RSS decreased
  on all ten generated cases. For declared trees it fell from 8,796 to
  7,876 KiB and for inferred named callbacks from 9,004 to 8,580 KiB.
* Lexing and name lookup still account for substantial work on large
  generated inputs. A separate lookup experiment gave inconsistent
  results. Each specialization still reads its body and discovers
  captures again. The rare extra capture variants use a linear search.
* Particles ran in 160 seconds against roughly half a second for stock.
  An earlier single free list took 235 seconds. These were individual
  runs under different loads. Returning records to their own page
  improves locality but each step still allocates, marks and walks a
  linked set of records. A contiguous representation for homogeneous
  records could avoid much of that traffic.
* The 68 remaining first failures include 45 unsupported expressions,
  15 signature failures, six import failures and two unresolved names.
  Thirteen diagnostics point to standard input. Text and byte streams,
  multiple aggregate layouts and richer signatures would reach beyond
  the current numeric subset. Natural and signed list elements still
  share one type. Fold inputs can incur a copy even without mutation.

## One demand-driven native compiler

Compared `2904829f6` with `57b7c0f4d` using Rust 1.99.1, the locked
release profile and no extra Rust flags. Stock was built separately on
main at `8035d5461`. The benchmarks checkout was `88f7d1b`. Only the
older compiler has the strict `ssa` command. Older sections below describe
the commands available at the time.

The core grew from **8,532 to 8,626 physical lines**, including tests,
assembly, the ELF header and build machinery. The new parser mutation
and specialization limit tests account for 57 lines. The shared syntax
crate grew by 34 lines separately. The release binary went from
2,514,808 to 2,511,056 bytes.

### Independent checks

The strict and demand schedules used the same type checker and emitter.
Both compiled `-1.max(2)` as 2. Running the program with stock exposed
the error. The checker now applies the method first and negates the
result. A separate mutation experiment found 18 malformed calls such
as `size(,)` that only the old demand schedule accepted. The production
parser rejected all 18.

* On 426,371 distinct token mutations, the final reader rejected all
  382,978 inputs rejected by the production parser. It compiled 7,023
  and rejected another 36,370 for reasons beyond grammar acceptance.
  The smaller mutation test in the Rust suite runs on every test build.
  This checks syntax acceptance only. In particular, tiny still treats
  `Nat` and `Int` alike in places where stock distinguishes them.
* All 69 Rust tests passed. Another 3,094 mixed programs and 4,726
  grammar cases agreed with the previous demand compiler. Callback tests
  covered 28 nested cases and 12 combinations of callback order, arity
  and signatures. The specialization guard now accepts 258 and 511
  concrete variants with a floating argument and stops unresolved
  scalar and pair cycles.
* All 404 syntax results matched. The compiler built **10 of 81**
  unmodified benchmark roots. All ten executables were byte-identical
  across all three schedules and passed 192 output checks against
  stock and the checked-in answers. Renaming 44 library method names
  and rebuilding also preserved all ten images.

### Cold compilation

Each process built a fresh executable on one logical CPU with the OS
page cache warm and no compiler cache. The final run measured one
workload at a time and shuffled the compiler order within trials.
Across 41 trials per real program, the pooled wall medians were
**2.018 ms** for old strict, **1.930 ms** for old demand and **1.897 ms**
for new demand. The small change from old demand was within the
variation across runs. Separately, 13 trials of `tiny/benchmarks.py`
gave a median of the ten program medians of 46.08 ms for stock and
1.73 ms for demand.

The table gives median wall milliseconds and new throughput in thousands
of physical lines per second. Declared cases count the signature lines.
The first six rows use 35 trials each. The last four use 23. The harness
ran every emitted image and checked the result.

| Workload | Lines | Old strict | Old demand | Demand | kLOC/s |
|---|---:|---:|---:|---:|---:|
| Scalar | 8,192 | 16.28 | 11.16 | 11.74 | 698 |
| Scalar with signatures | 16,383 | 19.23 | 14.68 | 14.61 | 1,122 |
| Tree | 16,385 | 24.91 | 18.58 | 17.36 | 944 |
| Tree with signatures | 24,576 | 28.85 | 21.44 | 20.31 | 1,210 |
| Named callbacks | 16,384 | 37.56 | 27.38 | 26.51 | 618 |
| Named callbacks with signatures | 24,575 | 39.58 | 31.66 | 29.90 | 822 |
| Local bindings | 8,192 | | 31.98 | 17.32 | 473 |
| Local bindings with signatures | 16,383 | | 30.48 | 20.12 | 814 |
| Capturing lambdas | 8,193 | | 30.12 | 20.49 | 400 |
| Capturing lambdas with signatures | 16,384 | | 32.63 | 24.60 | 666 |

Inferred scalar compilation regressed by 5%. Named callbacks saved
3–6%. Counting only lines other than signatures gave 561, 807 and
548 kLOC/s for the declared scalar, tree and named callback cases.
One million lines per second remains workload dependent.

The following tests used 15 trials and compared complete images.
The lambda scaling test uses a balanced tree of calls with one capture
at each leaf. Lambda definitions now have source-ordered spans and the
checker stores captures in one array indexed via definition numbers.

| Workload | Old demand ms | Demand ms | Old peak KiB | Peak KiB |
|---|---:|---:|---:|---:|
| 4,096 capturing lambdas | 26.75 | 16.96 | 7,392 | 6,876 |
| 8,192 capturing lambdas | 62.70 | 32.38 | 12,100 | 11,216 |
| 16,384 capturing lambdas | 226.53 | 74.30 | 21,476 | 20,412 |
| 8,191 imported functions | 21.35 | 13.44 | 9,432 | 5,980 |
| Same import, all unused | 11.76 | 8.92 | 9,440 | 5,232 |
| 64 linked modules | 13.45 | 8.99 | 8,544 | 5,484 |
| Imported named callbacks | 43.35 | 29.79 | 15,456 | 10,320 |

Bodies with lambdas still need temporary syntax trees. Repeated
specializations still reread the body tokens. A file with interleaved
imports or exports still uses a full module tree. These are the next
places to look for compile time savings. Generated code performance
was unchanged on the real programs. At check sizes the largest
slowdowns relative to stock were Blur (14.30×), Matmul (6.86×) and
Jacobi-2D (2.67×).

For the two new workloads use `tiny/throughput.py --bindings` or
`--lambdas` with the arguments in [CORE.md](CORE.md). The `--baseline`
option compares demand builds across revisions.

## Fusion on SSA

This comparison starts at `456b5dd57` and ends at `282f3344c`.
Both `ssa` and `demand` now emit SSA directly, summarize functions before
ownership analysis and write native code one function at a time. Strict
SSA indexes the full syntax first. Demand can skip building temporary
syntax trees for simple reachable bodies. It still checks unused syntax.
The compiler no longer constructs a second expression IR or retries a
failed build. The `front-ssa` and `front-stream` commands are retired.
Older sections describe the commands at the revisions measured.

The core shrank from **8,849 to 8,532 physical lines**, counting tests
in the core files, assembly, the ELF header and build machinery. The
release compiler shrank from 2,601,176 to 2,514,808 bytes. All builds used
Rust 1.99.1 and the same locked release profile with no extra Rust flags.
Stock Faun was built separately on main at `8035d5461`. The benchmarks
checkout was `88f7d1b`.

### Correctness and coverage

* All 404 syntax results matched the baseline. Both modes compiled **10
  of 81** unchanged benchmark roots. All 192 output comparisons per mode
  matched stock and the checked-in answers. Strict and demand produced
  identical executables for all ten.
* All 66 Rust tests passed. The list harness checked 315 executions.
  Another 160 generated pipelines passed in both modes. The recursive
  tests exercised ten programs, materialized execution and 2,047 generated
  matches. Twenty-five variants of the irregular fold agreed with
  materialized execution at six depths each.
* Two additional differential suites compared 3,094 mixed programs and
  4,726 grammar cases against the previous demand compiler. No successful
  build was lost. Removing the retry changed some diagnostics. The first
  SSA-only version also lost deeply nested expressions. The shared reader
  now uses the previous demand budget of 512. All 422 changed images
  matched the previous results at two argument counts. Eleven newly
  accepted guard chains matched stock.

### Cold builds

A fresh process compiled each input on one logical CPU with a new output
path. The OS page cache stayed warm. The timer includes loading the
compiler and closing the output file. There is no application cache.
Across the ten real programs, 41 shuffled trials per program gave
median strict SSA times of **2.211 → 2.195 ms** and demand times of
**2.212 → 2.196 ms**. These differences are small relative to run-to-run
variation. In a separate nine-trial run of `tiny/benchmarks.py`, the median
of the ten per-program medians was 44.07 ms for stock, 2.11 ms for
strict SSA and 2.11 ms for demand.

The table gives thousands of physical lines per second from median wall
time in `tiny/throughput.py`. Each trial shuffles both modes and both
revisions and runs every image. Declared workloads count signature lines.
The ordinary workloads used 31 trials, callbacks 21 and the extra unused
definition 17. The mixed workloads include one function with a local
binding. We repeated those workloads for 62 trials in total.

| Workload | Strict before | Strict after | Demand before | Demand after |
| --- | ---: | ---: | ---: | ---: |
| Scalar, inferred | 485 | 499 | 664 | 692 |
| Scalar, declared | 802 | 858 | 1,198 | 1,177 |
| Tree, inferred | 536 | 533 | 786 | 785 |
| Tree, declared | 778 | 881 | 1,071 | 1,166 |
| Scalar mixed, inferred | 390 | 430 | 555 | 575 |
| Scalar mixed, declared | 591 | 614 | 833 | 864 |
| Tree mixed, inferred | 605 | 593 | 839 | 847 |
| Tree mixed, declared | 813 | 825 | 1,086 | 1,071 |
| Callbacks mixed, inferred | 298 | 277 | 358 | 355 |
| Callbacks mixed, declared | 462 | 460 | 549 | 602 |
| Scalar with unused definition, inferred | 344 | 359 | 474 | 496 |
| Scalar with unused definition, declared | 669 | 664 | 857 | 827 |
| Tree with unused definition, inferred | 629 | 617 | 795 | 811 |
| Tree with unused definition, declared | 804 | 827 | 1,102 | 1,121 |

The two declared demand cases on ordinary inputs exceeded a million
lines per second. Excluding signatures they reached 589k scalar and
777k tree body lines per second. Simple scalar arithmetic and callbacks
remain well below a million. The strict inferred callback case took
about 7% longer. Variance between runs on this shared machine was large,
so small changes in either direction are inconclusive.

### Fusion and runtime

The list chain filters and maps 8,000,240 elements. The previous direct
paths allocated an intermediate array. In nine rotating trials the new
loop ran in **10.42 ms strict and 10.21 ms demand**, down from 67.22 and
67.94 ms. The old expression-based `front-stream` already ran this loop in
10.28 ms. The new image is 354 bytes against its 352 bytes. A cancelled
allocation still occupies an SSA value number. The generated 8,186-function
list program shrank from 1,520,230 to 479,114 bytes. Its cold build took
29.05 ms strict and 27.13 ms demand, down from 33.59 and 31.89 ms.

The irregular tree at depth 26 regressed from **2.53 to 3.93 ms** in
demand. The SSA rewrite specializes constructors but still evaluates a
subtree ignored by the spine reader. Strict SSA took 3.98 ms. Materializing
the tree took 20.66 ms. These are medians of 28 fresh executions. The
compiler keeps bounded copies of eligible builder SSA for this optimization.
The common list and uniform tree paths need only length and traversal facts.

Eight of the ten real executables were byte-identical to the previous
compiler. Blur and Varint each shrank by 216 bytes. Across 19 trials,
Blur at size 192 ran in 100.26 ms against 99.15 ms previously and 2.00 ms
on stock. Varint at one million ran in 195.97 ms against 193.51 ms
previously and 55.95 ms on stock. Those large gaps to stock remain.

### Reproduction

Build the previous revision in a separate worktree and use a sibling
checkout of main for stock. From the current checkout run the following.

```sh
out=$(mktemp -d)
tiny=target/release/tiny-core
base=../previous/target/release/tiny-core
stock=../faun/target/release/faun
cargo build --release --locked -p faun-tiny --bin tiny-core
cargo test --release --locked -p faun-tiny -p faun-syntax
python3 tiny/throughput.py "$tiny" "$out/normal.csv" --baseline "$base" --runs 31
python3 tiny/throughput.py "$tiny" "$out/mixed.csv" --baseline "$base" --mixed --runs 31
python3 tiny/throughput.py "$tiny" "$out/callbacks.csv" --baseline "$base" --mixed --callbacks --runs 21
python3 tiny/throughput.py "$tiny" "$out/unused.csv" --baseline "$base" --mixed --unused 1 --runs 17
python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks --census
python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks --runs 9
python3 tiny/adt.py "$stock" "$tiny" "$out/adt" --runs 5
python3 tiny/fusion.py "$stock" "$tiny" "$out/lists" --runs 9
```

## Per-function parsing

The comparison runs from `51fd8ad7e` to `91f1b1b48`. Use `demand` for
native builds. The `ssa` command runs the full syntax pass and disables
the fusion retry. It provides a reference for changes to the index and
direct code generation. Both use the same expression parser and SSA builder.
The separate `grammar` command is retired. Older sections below describe
the commands at the revisions measured.

### Cold builds with a mix of definitions

Inserting `rich(x) -> (y = x + 1 y)` in the middle of a file used to make
the parser build temporary trees for all its functions. Now the parser
visits that definition and skips the surrounding simple bodies. It can
also read a complex signature separately from the body it describes.

The table gives thousands of physical lines per second from median wall
time, including signature lines. Each build ran on one CPU in a fresh
process with a new source and output path. The harness interleaved the four
builds, compared executable bytes and ran every image. There were 31
trials per scalar and tree case and 21 per callback case. Both revisions
used Rust 1.99.1 and the same locked release flags.

| Mixed workload | Strict before | Strict after | Demand before | Demand after | Demand time change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scalar inferred | 426 | 462 | 468 | 541 | −13% |
| Scalar declared | 699 | 752 | 715 | 1,027 | −30% |
| Tree inferred | 601 | 537 | 481 | 747 | −36% |
| Tree declared | 777 | 826 | 772 | 1,158 | −33% |
| Callbacks inferred | 311 | 335 | 368 | 399 | −8% |
| Callbacks declared | 503 | 476 | 489 | 570 | −14% |

Excluding signatures, the declared cases reached 513k, 772k and 380k
body lines/s in demand. Adding an unused simple definition as well
reduced demand time by 21–43% against the old build in 17 trials per
scalar and tree case. The final syntax check can skip the bodies already
visited during indexing and emission.

With the binding removed, all bodies qualified for direct emission before
and after the change. Results were mixed. In particular, inferred tree
took 9% longer in demand and 10% longer in strict SSA.

| Simple workload | Strict before | Strict after | Demand before | Demand after |
| --- | ---: | ---: | ---: | ---: |
| Scalar inferred | 465 | 475 | 573 | 573 |
| Scalar declared | 729 | 678 | 1,095 | 1,051 |
| Tree inferred | 673 | 610 | 928 | 848 |
| Tree declared | 813 | 824 | 1,162 | 1,256 |

### Real programs

The previous demand index needed a tree for every supported root.
A probe now counted ten deferred bodies across six roots. Quicksort had
four, Primes two, and Fibonacci, Blur, Spectral Norm and Jacobi-2D had
one each. Across all ten programs, the probe counted 1,000 allocation
and reallocation requests in demand and 992 in strict SSA.

There was no clear speedup on small programs. Across 41 interleaved
trials the median of per-program median cold build times rose from 2.01
to 2.16 ms in demand. Strict SSA stayed near 2.06 ms. In a separate
51-trial run with `TINY_TIME=1`, demand fell from 2.61 to 2.50 ms.
Between reading the root and writing the image it took 179 µs before
and 175 µs after. Process launch and I/O account for most of the time
on these programs.

The nine-trial stock comparison gave 58.39 ms for stock, 1.78 ms for
strict SSA and 1.86 ms for demand. Both schedules compiled **10 of 81**
unchanged roots at `88f7d1bce`. All ten images and 71 rejection messages
matched their respective previous builds. Each schedule passed 192
output checks against stock at `8035d5461`. At the default check sizes
the largest runtime gaps in demand were Blur (19.3× stock), Matmul (6.7×),
Varint (4.7×) and Jacobi-2D (3.9×). Short process timings varied
considerably even for identical images.

### Checks and size

All 65 Rust tests passed and token and item counts matched on 404 files.
Demand matched its previous build exactly on 3,094 mixed programs and
on a separate suite of 4,726 generated inputs. On the mixed suite, both
demand revisions accepted eight programs strict SSA rejected and differed
from strict SSA in 138 error messages. The fusion retry can compile four
of the stream fixtures that direct emission alone rejects.

The native compiler grew from 8,714 to **8,849 physical lines**, including
assembly, tests and build machinery. The regression test accounts for
41 lines. The shared syntax crate shrank by four lines. The release
executable grew from 2,589,336 to 2,601,176 bytes.

### Repeating the comparison

Save the previous locked release binary as `$base` and build the current
checkout with the same flags. Keep benchmarks and a checkout of stock
Faun beside this worktree.

```sh
cargo build --release --locked -p faun-tiny --bin tiny-core
cargo test --release --locked -p faun-tiny -p faun-syntax
tiny=target/release/tiny-core
python3 tiny/throughput.py "$tiny" /tmp/mixed.csv --baseline "$base" --mixed --runs 31
python3 tiny/throughput.py "$tiny" /tmp/simple.csv --baseline "$base" --runs 31
python3 tiny/throughput.py "$tiny" /tmp/apply.csv --baseline "$base" --mixed --callbacks --runs 21
python3 tiny/throughput.py "$tiny" /tmp/unused.csv --baseline "$base" --mixed --unused 1 --runs 17
python3 tiny/benchmarks.py ../faun/target/release/faun "$tiny" ../benchmarks --runs 9
```

## Direct emission from the expression grammar

At `4fe0a6733`, `grammar` compiles the same **10 of 81** unchanged
benchmark roots as strict SSA at `670239021`. The ten executables were
byte-identical and the 71 diagnostics matched. All three schedules passed
192 output checks each against stock Faun at `8035d5461`. Grammar counts
matched on all 404 files. The Rust suites passed 64 tests. On 4,726
generated inputs, the new schedule matched the previous strict build on
1,266 images and 3,460 errors, including the byte offsets.

The native compiler grew from 8,628 to **8,714 physical lines**, including
tests, assembly and build machinery. The shared syntax crate grew by 136
lines, including 25 lines of tests. The release binary grew from 2,577,456
to 2,589,336 bytes.

### Cold compilation

The comparison uses the previous release builds of `ssa` and `demand`
and the new `grammar` schedule. The table gives thousands of physical
lines per second from median wall time. The harness shuffled schedules
on one CPU, with a fresh process, source path and output path per trial.
It ran every executable and compared its bytes across all three schedules.
There were 37 trials per scalar and tree case and 27 for callbacks.
All builds used Rust 1.99.1 with the locked release profile.

| All functions used | Strict SSA | Demand | Grammar |
| --- | ---: | ---: | ---: |
| Scalar inferred | 448 | 592 | 593 |
| Scalar declared | 857 | 1,167 | 1,138 |
| Tree inferred | 660 | 863 | 827 |
| Tree declared | 821 | 1,191 | 1,075 |
| Callbacks inferred | 341 | 442 | 416 |
| Callbacks declared | 419 | 655 | 582 |

Excluding signature lines, the declared cases reached 569k, 717k and
388k body lines/s in `grammar`. It took 18–28% less time than strict SSA.
The old demand schedule already skipped the initial syntax pass for
these inputs. With every function used, the new schedule was within 1%
on inferred scalar and took 3–13% longer on the other five cases.

### Unused functions

Adding one unused definition previously sent the whole file through
the syntax parser after code generation. The specialization table already
records which definitions were reached. The parser now skips those ranges
and reads the unused definitions in one pass. These are median milliseconds
over 27 trials. The last two columns use a separate workload with one
unused definition per original line before the entry point.

| Case | One, strict | One, demand | One, grammar | Many, demand | Many, grammar |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scalar inferred | 18.23 | 16.35 | 12.88 | 21.88 | 20.31 |
| Scalar declared | 21.82 | 20.12 | 17.82 | 32.14 | 26.22 |
| Tree inferred | 23.54 | 22.56 | 17.52 | 34.18 | 31.95 |
| Tree declared | 31.85 | 31.08 | 20.24 | 51.53 | 43.47 |

To isolate the parser change, a control build kept the new validation
and range skipping but restored the two older expression parsers. Over
27 interleaved trials, the shared parser took 4–6% less time than the
control with every function used. With one unused function the difference
ranged from 3% faster to 10% slower. The large win on unused definitions
comes from skipping work. Sharing precedence rules gave no consistent
speedup across workloads.

A single unused definition with a local binding, `f(x) -> (y = x + 1 y)`,
sent the whole file back through the full parser. In 21 trials the new
schedule took 4% less to 16% more time than strict SSA. The next useful
experiment is to choose how to parse each definition independently.
That would let a simple recursive function use direct emission even when
another function in the same file contains a block or a lambda.

### Real files

All ten native benchmarks still build a temporary tree during indexing.
For example, the callback in Fibonacci's entry point makes the whole file
take that path. Strict SSA and grammar then both read the recursive body
again. An allocation probe counted 992 requests in strict SSA and 1,022
in grammar across the ten programs. Peak live heap was nearly identical
on the synthetic workloads as well. On inferred scalar, grammar made 83
requests and strict SSA made 93. Both peaked at 4.01 MB.

Across 41 interleaved trials, the median of per-program median build
times was 2.22 ms for the previous strict build, 2.25 ms for the previous
demand build and 2.25 ms for grammar. New strict SSA and demand both
took 2.29 ms. A separate 11-trial run including stock gave 65.69 ms for
stock, 2.44 ms for old strict SSA, 2.56 ms for old demand and 2.68 ms for
grammar. The generated programs still ran slower than stock on Blur
(13.9×), Matmul (7.5×), Jacobi-2D (3.8×) and Spectral Norm (1.7×) at
the default check sizes.

### Repeating the comparison

Build each revision with `cargo build --release --locked -p faun-tiny
--bin tiny-core` and save the older executable as `$base`. Build stock
separately from main. These commands use the checkout of benchmarks at
`88f7d1bce`.

```sh
tiny=target/release/tiny-core
stock=../faun/target/release/faun
python3 tiny/throughput.py "$tiny" /tmp/all.csv --baseline "$base" --grammar --runs 37
python3 tiny/throughput.py "$tiny" /tmp/one.csv --baseline "$base" --grammar --unused 1
python3 tiny/throughput.py "$tiny" /tmp/many.csv --baseline "$base" --grammar --unused
python3 tiny/throughput.py "$tiny" /tmp/apply.csv --baseline "$base" --grammar --callbacks
python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks --baseline "$base" --grammar --runs 11
```

## Reusing syntax, flat blocks and callback specializations

The comparison is from `dc3e00a01` to `49b3d3954` using Rust 1.99.1,
locked release builds and the same Linux x86-64 machine. Both schedules
compile **10 of 81** unchanged roots from `88f7d1bce`. Each produced
identical executables to the previous revision on the ten benchmarks
and four scalar and tree workloads. The 71 rejection diagnostics matched.
The grammar counts agreed on all 404 files. Each schedule passed 192
default output checks against stock. All 62 Rust tests passed, along with
the library rebuild, recognition, ownership, numeric and semantic checks.
The rebuild preserved 20 images after renaming 44 library methods.

The compiler grew from 8,579 to **8,628 physical lines** including tests,
assembly and build machinery. The binary shrank from 2,583,872 to
2,577,456 bytes. There are no changes to shared syntax in this revision.

### Single-threaded cold builds

The table gives thousands of physical lines per second, counting signatures.
`tiny/throughput.py` interleaved 37 trials per case and schedule, or 27
with `--callbacks`, on one CPU. Each trial used a fresh compiler process
and output path. Each executable ran after the timer stopped. Rates use
median wall time. The callback case calls one function twice for each of
8,191 callback targets, exercising both insertion and lookup.

| Workload | Strict before | Strict after | Change | Demand before | Demand after | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Scalar inferred | 396 | 407 | +3% | 545 | 569 | +4% |
| Scalar declared | 798 | 813 | +2% | 1,195 | 1,301 | +9% |
| Tree inferred | 533 | 529 | −1% | 705 | 734 | +4% |
| Tree declared | 724 | 754 | +4% | 1,024 | 1,099 | +7% |
| Callbacks inferred | 331 | 366 | +11% | 435 | 511 | +17% |
| Callbacks declared | 506 | 584 | +15% | 669 | 812 | +21% |

In the declared cases, excluding signature lines gives 406k, 503k and
389k body lines/s in strict SSA and 651k, 733k and 541k in demand.
The largest gains came on callbacks. The 4% wall-time gain on inferred
tree in demand shrinks to 0.2% in CPU time.

Across the ten real programs, the median of 41-trial per-program medians
**increased** from 1.62 to 1.71 ms in strict SSA and from 1.68 to 1.71 ms
in demand. These results give no evidence of a speedup on small files.
A separate seven-trial `tiny/benchmarks.py --runs 7` comparison gave
57.83 ms for stock from a separate worktree at `8035d5461`, 1.77 ms for
strict SSA and 1.83 ms for demand. The programs themselves are unchanged.
At the default check sizes, Blur took 11 to 12 times as long as stock,
Matmul about 7 times and Jacobi-2D about 3 times.

### What changed

The [working set](CORE.md#what-stays-live) now has one instruction
array per function. Block records dropped from 80 to 64 bytes. A probe
at native emission counted the capacity of the block, instruction, edit,
operand and literal buffers. The median of the ten programs' largest
buffers fell from 6,048 to 3,488 bytes. Total allocation and reallocation
requests in strict SSA fell from 1,188 to 992 across the ten programs.
These counts exclude stack storage. Timing runs used uninstrumented
binaries.

A single table shares argument suffixes for additional specializations.
On inferred callbacks, strict allocation requests fell from 8,306 to
114 and demand from 8,296 to 104. The strict peak live heap fell from
9.80 to 9.44 MB. With six logical arguments and the same number of
callback targets, reusing a scratch vector helped bring the strict
request count from 24,697 to 124. The existing guard on unresolved
specializations can still reject more than 257 variants with some
concrete types, including `F64`.

The compiler tracks open loops directly. With fusion disabled an owned
subtree captured in a loop could previously cause a runtime trap.
The checker now rejects this unsupported capture.

### Where another parse pays off

On semantic failure, validated files no longer go back through the
parser for diagnostics. Demand can validate skipped definitions directly
from the original tokens, without rebuilding the index. In 23 interleaved
trials on the inferred scalar file, adding one unused definition took
demand from 20.35 to 16.22 ms. Replacing the entry call with an unknown
name took strict SSA from 19.09 to 9.99 ms. A malformed unused body took
demand from 51.08 to 16.85 ms and strict SSA from 16.05 to 17.88 ms.
Error diagnostics matched in each case.

Strict SSA still checks the grammar and reads reachable bodies from
tokens. We tested retaining prefix expression shapes, storing infix
widths, including nested call arguments and indexing shapes by token
for multi-clause functions. None consistently beat the token reader.
For example, the last alternative added 137 lines and two bytes per
token. In 17 interleaved trials it cut declared tree compilation from
31.79 to 29.34 ms but raised inferred callback compilation from 51.21
to 55.09 ms. We left the experiments out of the compiler. The remaining
question is whether the grammar can produce a compact representation
directly, avoiding the cost of copying a temporary tree into another
structure.

## Smaller working sets for indexing and SSA

This comparison uses `574722b43` before the refactor and `8e04a1d27`
after it. Both schedules still compile **10 of 81** unchanged benchmark
roots at `88f7d1bce`. For each schedule the ten executables, four synthetic
executables and 71 failure diagnostics matched the previous build byte for
byte. Each schedule passed 192 output checks against stock. The previous
full-size results below apply to the same images. This run used the
default check sizes.

The Rust suites passed 61 tests. The grammar run matched on 404 files.
A separate comparison of full and batched parsing used those files both
as written and after 400 extra definitions, with five endings including
four malformed ones. Item counts or error diagnostics matched on all
4,040 inputs. Rebuilding with 44 library method names changed preserved
20 benchmark images. Changes to library bodies and helper dependencies
also passed the rebuild checks.

### Single-threaded cold throughput

Both versions used Rust 1.99.1 and the locked release profile on Linux
x86-64. Three runs of `tiny/throughput.py --baseline` each interleaved
27 measured trials per compiler and schedule on one CPU. Each trial
compiled in a fresh process to a fresh path, then executed the output
and checked its exit status. The table uses the median of all 81 wall
times in each cell. Rates are thousands of physical lines per second.

| Workload | Strict before | Strict after | Change | Demand before | Demand after | Change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Scalar inferred | 338 | 380 | +12% | 492 | 536 | +9% |
| Scalar declared | 616 | 766 | +24% | 965 | 1,129 | +17% |
| Tree inferred | 449 | 586 | +30% | 780 | 871 | +12% |
| Tree declared | 584 | 719 | +23% | 910 | 1,071 | +18% |

The declared workloads add 8,191 signature lines each. Counting only
body lines gives 383k and 479k lines/s for strict SSA on declared scalar
and tree, and 564k and 714k for demand. The one-million figure depends on
both the schedule and the input. Absolute timings varied substantially
between runs. For example, the first 27 trials alone showed essentially
no change for strict scalar inferred and a small loss for demand tree
inferred.

On the ten real roots, 41 interleaved fresh builds per compiler and
schedule gave a median of per-program medians of **1.86 to 1.81 ms**
for strict SSA and **1.81 to 1.88 ms** for demand. Individual demand
medians rose as much as 16% for Blur. There is no consistent speedup
on these short files. A separate 21-trial sample using `TINY_TIME=1`
put the work from reading the input through closing the output at about
0.42 ms for both compilers. Process startup and exit account for much
of the wall time.

In a separate nine-trial run of `tiny/benchmarks.py --runs 9`, stock
from `main` at `8035d5461` built in 54.46 ms, strict SSA in 2.45 ms and
demand in 2.18 ms by the same median measure. Stock used the same release
settings, a separate worktree and a new cache directory for each build.
Generated code is unchanged. At the default check sizes, Blur still took
about 15 times as long as stock, Matmul 8 to 11 times and Jacobi-2D 4
to 6 times. Variation between schedules on identical binaries gives an
indication of timing noise.

### Allocation and layout

A separate instrumented copy counted Rust allocation and reallocation
requests, including startup, through image construction. Peak live heap
sums requested bytes, excluding allocator overhead. The probe checked
each output against the corresponding uninstrumented binary. The table
gives the request count and peak live heap in decimal MB.

| Workload | Strict before | Strict after | Demand before | Demand after |
| --- | ---: | ---: | ---: | ---: |
| Scalar inferred | 8,284 / 11.33 | 96 / 4.01 | 8,274 / 4.59 | 86 / 4.01 |
| Scalar declared | 16,500 / 17.33 | 116 / 5.28 | 16,476 / 6.56 | 98 / 5.28 |
| Tree inferred | 8,312 / 16.32 | 125 / 6.69 | 8,310 / 7.34 | 120 / 6.69 |
| Tree declared | 16,527 / 17.43 | 140 / 8.42 | 16,512 / 9.77 | 132 / 8.42 |

Median peak RSS fell 38–46% in strict SSA and 6–16% in demand.
On Quicksort the request count went from 179 to 130, while peak heap
changed little. On Matmul the peak grew slightly from 21.6 to 22.0 kB.

| Record on x86-64 | Bytes before | Bytes after |
| --- | ---: | ---: |
| Definition | 40 | 20 |
| Specialization | 40 | 16 |
| Specialization argument | 24 | 12 |
| Signature type | 32 | 8 |
| Instruction | 40 | 16 |
| Instruction with result number | 48 | 24 |

[The layout](CORE.md#what-stays-live) keeps one token buffer and reuses
syntax trees in batches. Reachable bodies still undergo grammar validation
and a second token read in strict SSA. The recorded index time on declared
scalar fell from 15.7 to 10.3 ms, compared with about 4.1 ms in demand.
The remaining work includes token storage, direct checking and code
emission. A full name interner would have little reuse in the measured
global lookups. The inferred scalar workload looked up 8,191 distinct
names in 8,191 probes and the ten real roots made only 71 probes combined.
Local names and library lookups were excluded.

The compiler grew from 8,381 to **8,579 physical lines** under the counting
convention below. Shared syntax grew by another 110 net lines, including
30 lines of tests. The release binary grew from 2,525,688 to 2,583,872 bytes.
Per-block instruction vectors remain editable for ownership analysis.
Extra specializations still use per-definition hash tables. A workload
with many specializations of the same function would test that cost
more directly than these balanced call trees.

## Ordinary calls and pair returns

At `40291a4f4`, strict SSA and demand each compile **10 of 81** unchanged
roots at `faun-lang/benchmarks` revision `88f7d1b`. The additions since
`ee5792307` are Quicksort and Varint. Each mode passed 192 default output
checks and 10 more at the full sizes, including 10 million for both new
programs. The two modes wrote identical executables for all ten programs.
The grammar run agreed with the previous token and item counts on all
404 files. The Rust suites passed 60 tests.

The compiler has **8,381 physical lines**, up 793. This counts the files
under `tiny/src/core` including assembly and unit tests, `tiny/src/header.rs`,
`tiny/build.rs`, `tiny/catalogue.rs` and `tiny/intrinsics.rs`. The change to
the shared syntax crate adds another 22 net lines outside that count.
The release binary grew from 2,089,560 to 2,525,688 bytes. The build
includes the library sources needed for ordinary calls.

### What recognition buys

The compiler has 1,790 library entries with 50 recognized operations.
It no longer has a separate compiler and interpreter for scalar expressions.
Nine list traversals written locally and as library calls generated
identical optimized images. With `TINY_NO_RECOGNITION=1` both sets of
calls ran the Faun clauses instead. Both modes matched stock on seven
inputs with and without the optimization. Seven valid edits produced
stock results. The checker rejected four invalid definitions, including
two that mix independent generic callback types.

The rebuild test changed 44 method names, 20 type and constructor names
and one private helper. All 20 images were byte-identical after the
renames. When the renamed length recurrence counted by twos, four
elements produced eight. The changed implementation ran through ordinary
calls. The Rust source stayed fixed across these builds.

This switch covers a subset of operations. Host calls, low-level
representations, several list operations and custom natural-number
types still depend on recognition. Ordinary head/rest recursion copies
tails and can be quadratic. See [the boundary](CORE.md#library-facts-and-user-definitions).

### First failures in 71 programs

| First obstacle in strict SSA | Roots |
| --- | ---: |
| Unsupported signatures | 14 |
| Standard input | 13 |
| Imports | 6 |
| Record expressions | 5 |
| Larger or nested tuples | 5 |
| Top-level constants | 4 |
| Printing lines | 4 |
| Other expressions and calls | 20 |

These groups describe the first reported location. They overlap in
what a complete implementation would need. In particular, input support
would also need strings, results and callbacks for most of the 13 roots.

### Single-threaded measurements

Both compilers used Rust 1.99.1 and Cargo's locked release profile on
the same Linux x86-64 machine. Stock came from a separate worktree of
`main` at `8035d5461`. The previous tiny compiler was `ee5792307`.
Builds used fresh processes and paths, one CPU and no persistent cache.

The table gives thousands of physical lines per second in 27 interleaved
trials of each variant. Declared workloads include signature lines.

| Workload | Previous SSA | SSA | Previous demand | Demand |
| --- | ---: | ---: | ---: | ---: |
| Scalar inferred | 443 | 419 | 624 | 630 |
| Scalar declared | 604 | 573 | 973 | 908 |
| Tree inferred | 560 | 523 | 883 | 870 |
| Tree declared | 698 | 724 | 1203 | 1051 |

Across the ten programs the median of the per-program cold build
medians was **1.76 ms** in strict SSA, **1.70 ms** in demand and
**46.47 ms** in stock. The next table gives median times in milliseconds.
There were nine trials for each program except Fibonacci, which had
15. Full sizes were checked separately. Differences in run time
between the two modes measure noise on identical binaries.

| Program | Argument | Build stock | Build SSA | Build demand | Run stock | Run SSA | Run demand |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| fibonacci | 45 | 29.183 | 1.310 | 1.544 | 0.216 | 0.191 | 0.184 |
| primes | 10000000 | 48.380 | 2.389 | 1.708 | 23.321 | 41.778 | 27.733 |
| iterators | 100000 | 38.144 | 1.642 | 1.828 | 10.487 | 21.911 | 22.897 |
| quicksort | 100000 | 35.908 | 1.812 | 2.140 | 9.320 | 14.665 | 14.988 |
| varint | 100000 | 39.020 | 1.863 | 1.659 | 4.739 | 17.186 | 17.484 |
| matmul | 120 | 117.616 | 1.707 | 1.837 | 0.995 | 6.767 | 7.247 |
| jacobi-2d | 120 | 83.215 | 1.602 | 1.683 | 1.891 | 34.275 | 35.655 |
| spectral-norm | 120 | 88.710 | 1.709 | 1.555 | 0.830 | 1.340 | 1.371 |
| blur | 120 | 44.566 | 2.452 | 1.828 | 0.688 | 33.703 | 30.702 |
| mandelbrot | 512 | 73.723 | 1.966 | 1.673 | 26.628 | 26.675 | 27.396 |

Fibonacci and Mandelbrot met the 10% runtime target in this sample.
Quicksort ran at about 1.6 times the stock runtime and Varint at 3.6
to 3.7 times. The largest gaps were Blur and Jacobi-2D. These small
timing inputs can magnify startup costs. For example, the same Primes
executable gave two medians of 41.8 and 27.7 ms.

In a separate 13-trial comparison of the previous and current strict
images at the same sizes, Spectral Norm fell from 6.28 to 1.27 ms.
Mandelbrot and Matmul took 15% and 14% less time. Jacobi-2D fell 3%.
Blur rose 9%, Primes 5% and Iterators 3%. Fibonacci rose from 0.254
to 0.534 ms in that run, while its median in the comparison with stock
was 0.191 ms. Sub-millisecond timings varied too much to draw a firm
conclusion about the change. The emitter now keeps some numeric loop
values in registers and uses scalar AVX on supported compiler hosts.
The measured gaps leave room for better array layout, fewer bounds
checks and vectorization.

Demand now reuses the lexer buffer if indexing simple heads fails.
Strict SSA still validates a tree and reads reachable expression tokens
again. A separate ten-build profile of the declared tree workload gave
19.1 ms for lexing, parsing and indexing in strict SSA and 5.3 ms in
demand. Checking and emitting took 11.7 and 13.7 ms. The declared tree
was the only new workload to clear one million lines per second, in
demand mode. It fell 13% from the previous demand build. The other
three demand rates changed by +1%, −7% and −1% in table order. Strict
SSA changed by −5%, −5%, −7% and +4%. Any replacement for token
lowering must preserve syntax diagnostics on unreachable code.

## Rebuilding after library edits

At `296b059d8`, both modes compile 8 of the 81 unchanged benchmark
roots and pass 164 output comparisons each. All 404 files still parse.
The eight executables are byte-identical to the previous full-size
checks at `49c10c276`. The compiler has 7,588 physical lines including
assembly, tests under `tiny/src/core`, the header writer, the build
script and its three modules `catalogue.rs`, `intrinsics.rs` and
`recipes.rs`. That is 448 more lines than the previous build. The
binary grew by 3,608 bytes to 2,089,560 bytes.

The library checks use a private copy of the workspace.
After the first build, only Faun files change. The original catalogue
contains 1,790 entries. It has 46 recognized operations and 11 compiled
scalar expressions, including some identities. The other entries have
metadata only. See [the supported subset](CORE.md#library-facts-and-user-definitions).

The clean Cargo build took 25.08 seconds. In the second build we changed
42 method names, 20 type and constructor names and one private helper.
We left the language's `add`, `sub` and `mul` conventions in place. The
rebuild took 5.52 seconds. All 57 catalogue recipes survived the renames.
Both modes compiled copies of the eight programs with the corresponding
call sites renamed. All 16 executables matched the originals byte for byte.

The third build took 5.36 seconds. We changed the bodies of `Nat.min`,
`List.first` and `Bool.to_nat`, added `Nat.mix` and changed the index
step of a helper. Both modes followed the new arithmetic, Boolean and
list behavior. The helper change disabled the original indexing loop.
These tests check the prototype on edited sources. They do not certify
the edited package against stock Faun or its own `expect` statements.

In a separate test of the Cargo build script, running it 11 times
produced identical tables. The median was 390 ms, including assembling
the native helpers. This is part of building the Rust compiler. A
fresh Faun program does not pay this cost.

### Cold compilation and runtime

The following figures use the same machine and flags for the compilers
in each comparison. Stock is `8035d5461`. Before is the previous library
build at `0a6afaf22`. These are thousands of physical lines per second
in 27 interleaved single-threaded trials, including process startup and
signature lines. Use the commands below with the previous compiler as
`base`. Variation across workloads and repeated runs on this shared
machine exceeds the change in the overall figures.

| Workload | Before SSA | SSA | Before demand | Demand |
| --- | ---: | ---: | ---: | ---: |
| Scalar inferred | 385 | 359 | 537 | 572 |
| Scalar declared | 522 | 555 | 848 | 806 |
| Tree inferred | 415 | 469 | 705 | 751 |
| Tree declared | 583 | 595 | 886 | 851 |

The median across eight per-program build medians was 2.73 ms in strict
SSA, 3.04 ms in demand and 95.33 ms in stock. Times below are in ms for
the same arguments and trial counts as the previous run. Timing
differences between the two modes reflect noise on identical executables.
Blur still takes over 40 times as long to run as stock.

| Program | Argument | Build stock | Build SSA | Build demand | Run stock | Run SSA | Run demand |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci | 45 | 59.850 | 3.435 | 2.721 | 0.623 | 0.219 | 0.571 |
| Primes | 10000000 | 59.692 | 2.942 | 3.093 | 43.230 | 47.697 | 45.621 |
| Iterators | 100000 | 85.279 | 5.151 | 3.445 | 16.923 | 55.990 | 58.343 |
| Matmul | 120 | 151.389 | 1.776 | 2.902 | 0.994 | 12.347 | 13.318 |
| Jacobi-2D | 120 | 158.699 | 2.014 | 2.436 | 2.533 | 36.489 | 45.365 |
| Spectral Norm | 120 | 122.960 | 2.514 | 3.447 | 1.534 | 10.773 | 9.114 |
| Blur | 120 | 50.976 | 2.174 | 2.980 | 0.799 | 33.441 | 32.936 |
| Mandelbrot | 512 | 105.375 | 3.448 | 3.951 | 32.220 | 41.341 | 39.485 |

## Library build and recognition

At `49c10c276`, strict SSA and demand each compile 8 of 81 unchanged
programs. The grammar check still passes all 404 files. The previous
build at `83f425375` compiled the same eight. Both builds use Rust 1.99.1
with the locked release profile. Stock is still main at `8035d5461`.
The benchmark checkout is `88f7d1bce`.

The compiler now has 7,140 physical lines, up from 5,806 before the library
work. Count the files under `tiny/src/core`, including tests and assembly,
plus `tiny/src/header.rs`, `tiny/build.rs`, `tiny/catalogue.rs` and
`tiny/recipes.rs`. The count excludes shared syntax code and the generated
333,316-byte Rust table. The compiler binary grew from 1,871,544 to
2,085,952 bytes.

The [library catalogue](CORE.md#library-facts-and-user-definitions)
has 1,790 definitions, 1,788 signatures and 2,301 clauses. Of the
definitions, 128 have a signature only. The checker can expand 37
operations and nine scalar expressions from the table. The other
entries supply metadata. Existing direct handlers for host calls,
Boolean lists and formatting still cover some calls independently.

The test programs for nine list traversals and a renamed successor
type matched stock. The equivalent program pairs in the tests produced
byte-identical executables. Each mode rejected ten altered list definitions
and eight altered arithmetic definitions. The SSA test checks that taking
the size after a map needs zero length loads and adding a filter needs one.

### Benchmark results

Each mode passed 164 output comparisons against stock and checked-in
answers. The two modes produced identical executables on all eight roots.
Six images were identical to those checked at full size in the earlier
run. Reusing known lengths changed Blur and Spectral Norm. We checked
both changed images against stock again at full size.

Times are in ms. Each row gives the median of nine runs, 15 for Fibonacci.
The median across the eight build times is 85.94 ms for stock, 2.09 ms for
strict SSA and 2.12 ms for demand. Only Fibonacci and Primes ran within
10% of stock in both modes. Blur took about 50 times as long.

| Program | Argument | Build stock | Build SSA | Build demand | Run stock | Run SSA | Run demand |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci | 45 | 31.079 | 1.195 | 1.256 | 0.211 | 0.173 | 0.163 |
| Primes | 10000000 | 48.275 | 2.079 | 2.871 | 23.640 | 21.528 | 23.727 |
| Iterators | 100000 | 57.959 | 2.093 | 1.952 | 11.242 | 30.342 | 32.378 |
| Matmul | 120 | 120.283 | 1.700 | 1.588 | 0.692 | 9.766 | 10.333 |
| Jacobi-2D | 120 | 113.649 | 3.378 | 2.290 | 2.654 | 69.223 | 64.733 |
| Spectral Norm | 120 | 122.763 | 1.649 | 1.788 | 1.128 | 9.558 | 8.296 |
| Blur | 120 | 58.234 | 3.250 | 2.297 | 0.789 | 38.743 | 39.391 |
| Mandelbrot | 512 | 165.264 | 3.799 | 4.677 | 50.712 | 64.883 | 56.446 |

### Cold throughput with the catalogue

These are medians in thousands of physical lines per second. We pooled
two interleaved runs of 27 and 54 trials with the same pinned CPU and
fresh processes. Before refers to `83f425375`. The geometric mean of
the four throughput ratios fell 0.2% for SSA and 4.8% for demand. The
shared machine varied enough to move the declared tree demand result
from 909 to 1,090 between the two runs. The comparison includes all
compiler changes since that revision.

| Workload | Before SSA | SSA | Before demand | Demand |
| --- | ---: | ---: | ---: | ---: |
| Scalar inferred | 306 | 286 | 456 | 425 |
| Scalar declared | 492 | 507 | 793 | 780 |
| Tree inferred | 492 | 499 | 859 | 785 |
| Tree declared | 623 | 632 | 1047 | 1026 |

The full parser still accounts for much of the strict time. In a separate
ten-run sample on the declared tree, parsing and indexing took 21.7 ms
in strict SSA and 5.7 ms in demand. The checker still reads reachable
body tokens after strict validation.

### First failures

The new `map_with_state` loop gets past the old first failure on nine
roots. Seven immediately need signatures for helpers returning a pair.
The other two reach a record literal or an associated call. Passing a
pair between functions is the next place to work. Local pairs already
travel through a loop as two SSA values.

| First obstacle in strict SSA | Roots |
| --- | ---: |
| Unsupported signatures | 15 |
| Standard input | 13 |
| Record forms | 6 |
| Imports | 6 |
| Larger or nested tuples | 5 |
| Printing lines | 4 |
| Constants | 4 |
| List types | 2 |
| Other expressions and calls | 18 |

## Earlier benchmark expansion

At `06199ec5b` both SSA schedules compiled 8 of 81 unchanged roots from
`faun-lang/benchmarks` at `88f7d1bce`. Both compiled 2 at `da769e713`.
All 404 files under `library`, `examples` and the benchmark programs
still passed syntax checking. Counting `tiny/src/core` (including
assembly), `tiny/src/header.rs` and `tiny/build.rs` gives 5,806 lines,
up from 4,384. This excludes the shared syntax crate.

### Outputs and timings

Each of the eight programs matched its checked-in answer and stock Faun
at full size. For each root the two modes produced byte-identical ELFs.
Full runs were checked once per distinct binary. The six new programs
also matched stock on 70 smaller arguments each, including zero.

We used Linux x86-64, Rust 1.99.1 and the default locked release profile
for all three compiler builds. Stock was a separate checkout of main
at `8035d5461`. Each timing includes starting a fresh process pinned to
one CPU. Each build used an empty cache path and a fresh output. The OS
page cache stayed warm. The harness rotates compiler order and checks
the output outside the build timer. The table shows medians in ms for
nine trials per program (15 for Fibonacci). Differences between runs
of identical ELFs give an idea of the noise on this shared machine.

| Program | Argument | Build stock | Build SSA | Build demand | Run stock | Run SSA | Run demand |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci | 45 | 45.247 | 2.203 | 2.080 | 0.343 | 0.315 | 0.322 |
| Primes | 10000000 | 38.613 | 1.577 | 2.101 | 22.535 | 20.539 | 20.701 |
| Iterators | 100000 | 39.014 | 1.632 | 1.762 | 8.199 | 21.531 | 26.007 |
| Matmul | 120 | 74.554 | 1.348 | 1.474 | 0.650 | 7.826 | 7.777 |
| Jacobi-2D | 120 | 95.474 | 1.661 | 1.905 | 2.219 | 49.940 | 47.893 |
| Spectral Norm | 120 | 100.177 | 1.731 | 2.025 | 1.191 | 6.468 | 6.805 |
| Blur | 120 | 90.259 | 3.762 | 2.846 | 0.666 | 36.175 | 46.102 |
| Mandelbrot | 512 | 81.793 | 1.853 | 1.488 | 24.751 | 32.116 | 34.249 |

Only Fibonacci and Primes met the 10% runtime target. Blur reads nine
neighbours for each interior pixel. It still tests each index and uses
a whole word per byte. Calls in loops save all earlier register values.
Matmul allocates a new row at each fold step, even when the runtime can
reuse a released buffer. Spectral Norm calls through a specialized
function for every matrix entry.

### Cold compilation

The table gives thousands of physical lines per second, counting
signature lines. We interleaved both revisions on one CPU for 27 trials
per case. Each trial compiled from source and checked the executable.

| Workload | Lines | Base SSA | SSA | Base demand | Demand |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scalar inferred | 8192 | 470 | 462 | 700 | 714 |
| Scalar declared | 16383 | 608 | 575 | 846 | 866 |
| Tree inferred | 16385 | 544 | 515 | 849 | 867 |
| Tree declared | 24576 | 638 | 683 | 1111 | 1107 |

In a separate ten-run sample using `TINY_TIME=1`, the median time from
reading the declared tree source to finishing its index was 17.0 ms for
SSA and 4.9 ms for demand. Checking and emitting the functions took
9.6 and 10.4 ms. Blur used the full parser in both modes and spent about
50 microseconds indexing. Process startup accounts for much of its
wall time.

Strict checking now reads signatures and lambda spans from the validated
tree. Lowering still reads body tokens, including a second read of small
array readers at inline sites. The production parser uses the tree to
validate statement placement and discarded expressions. Removing that
tree would require preserving those checks. An alternative is to keep
the tree through specialization and lower its expressions directly.
That would add a second lowerer while demand still reads tokens.

### Coverage gaps

The first strict failure in each of the remaining 73 roots gave these
groups on inspection. Fixing one can expose another in the same program.

| First obstacle | Roots |
| --- | ---: |
| Standard input | 13 |
| List.map_with_state | 9 |
| Unsupported signatures | 8 |
| Imports | 6 |
| Record forms | 6 |
| Larger or nested tuples | 5 |
| Printing lines | 4 |
| Constants | 4 |
| List types | 2 |
| Other expressions and calls | 16 |

## Reproduce

Follow [the build instructions](CORE.md#unchanged-benchmark-programs).
Build the base revision in a separate worktree with the same release
command and set `base` to that tiny-core binary.

```sh
export TINY_JOBS=1
python3 tiny/throughput.py "$tiny" "$out/paired.csv" --baseline "$base" --runs 27
measure_programs() {
    python3 tiny/benchmarks.py "$stock" "$tiny" ../benchmarks "$@"
}
measure_programs --programs fibonacci --size 45 --runs 15
measure_programs --programs primes --size 10000000 --runs 9
measure_programs --programs iterators quicksort varint --size 100000 --runs 9
measure_programs --programs matmul jacobi-2d spectral-norm blur --size 120 --runs 9
measure_programs --programs mandelbrot --size 512 --runs 9
```
