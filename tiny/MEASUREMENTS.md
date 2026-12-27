# Native benchmark measurements

At `06199ec5b` both SSA schedules compiled 8 of 81 unchanged roots from
`faun-lang/benchmarks` at `88f7d1bce`. Both compiled 2 at `da769e713`.
All 404 files under `library`, `examples` and the benchmark programs
still passed syntax checking. Counting `tiny/src/core` (including
assembly), `tiny/src/header.rs` and `tiny/build.rs` gives 5,806 lines,
up from 4,384. This excludes the shared syntax crate.

## Outputs and timings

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

## Cold compilation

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

## Coverage gaps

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
