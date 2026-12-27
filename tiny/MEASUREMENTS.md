# Native benchmark measurements

## Rebuilding after library edits

At `296b059d8`, both modes compile 8 of the 81 unchanged benchmark
roots and pass 164 output comparisons each. All 404 files still parse.
The eight executables are byte-identical to the previous full-size
checks at `49c10c276`. The compiler has 7,588 physical lines including
assembly, tests under `tiny/src/core`, the header writer, the build
script and its three modules `catalogue.rs`, `intrinsics.rs` and
`recipes.rs`. That is 448 more lines than the previous build. The
binary grew by 3,608 bytes to 2,089,560 bytes.

The [library checks](rebuild.py) use a private copy of the workspace.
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
measure_programs --programs iterators --size 100000 --runs 9
measure_programs --programs matmul jacobi-2d spectral-norm blur --size 120 --runs 9
measure_programs --programs mandelbrot --size 512 --runs 9
```
