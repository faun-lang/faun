# Which backend passes pay for themselves?

**Keep x86 jump threading. Test conservative call clobbers first if we want to simplify allocation.** The call-clobber change trades about 0.45% more Zstd image bytes for 1.53% less compiler work. Removing spill-frequency ordering as well saves only another 0.62 percentage points and produces repeatable slowdowns on individual programs.

These are experiments at a024bda, not changes to the release compiler. Negative numbers mean less work, shorter elapsed time or a smaller binary. Compiler instructions are Cachegrind counts for a fresh build of the Zstd CLI. Runtime is the geometric mean of median time ratios on 54 workloads, relative to the all-enabled compiler in the same batch.

| Experiment | Compiler instructions | Runtime | Zstd image |
|---|---:|---:|---:|
| Skip jump threading entirely | −4.64% | +34.50% | +3.62% |
| Run one basic jump cleanup round | −4.44% | +11.31% | +0.74% |
| Repeat basic cleanup to convergence | −3.94% | +8.27% | +0.65% |
| Also remove repeated comparisons | −3.63% | +8.56% | +0.65% |
| Keep conservative call clobbers (C) | −1.53% | −0.18% | +0.45% |
| Skip spill frequency tally and ordering (T) | −0.71% | +0.73% | +0.97% |
| Combine C and T | −2.15% | +0.46% | +1.47% |

## Where the averages hide differences

* Without jump threading, grep took 107% longer and Zstd encoding and decoding took 47% and 50% longer. Even the three limited versions missed the 5% average budget. They omit copying short runs and returns, so the next experiment here should preserve copying while reducing how much of the function gets scanned again.
* C uses the allocator's existing calling-convention fallback. No language semantics change. In two batches its average runtime moved by −0.89% and −0.18%. The latter's paired bootstrap interval was −1.50% to +2.52%. A small average cost remains possible. The largest slowdown in the final batch, scene at 9.37%, disappeared in the recheck.
* T preserves sharing among nonoverlapping spilled values. It removes the second ordering by frequency and puts saved registers before spills. A separate variant kept the tally but skipped renumbering. That saved 0.57% of compiler instructions for a 0.28% average runtime cost.
* C and T together cost only 0.46% on average (arithmetic mean +0.62%). On the longer recheck, Sudoku, grep, binary trees and Zstd decode slowed 26.72%, 12.14%, 9.20% and 6.65%. C alone changed the same programs by −1.25%, −1.01%, +4.55% and +1.96%. The combined change is within the aggregate budget, but losing this much on specific workloads buys little additional compilation speed.

The Sudoku recheck illustrates the limits of simulated counts. The baseline and combined images executed 828,786,187 and 828,786,184 simulated instructions, with the same branch count and less than 0.01% difference in simulated mispredictions. Those numbers do not explain the timing gap. Code alignment is one hypothesis worth testing on another host.

## Measurement

Faun a024bda, examples 94ea90d and Zstd 3c5117b, x86-64 Linux. Each batch uses one release compiler with experimental switches. Each timed build starts a fresh process and writes a fresh image with the OS file cache warm. The baseline Zstd image matched the previous uninstrumented build. All variants passed the Zstd interoperability checks.

The runtime suite comprises 41 quick workloads from examples, 11 from Faun and Zstd compression and decompression. Outputs were checked against the baseline and the examples' committed checks before timing. Seven runtime rounds per workload used shuffled order reversed on alternate rounds, pinned to one CPU with the examples quiet-host guard. The final recheck ran 16 rounds of selected workloads. The 95% interval resamples paired rounds within each workload 2,000 times. It describes only this suite and machine.

The final four paired Zstd builds had median times of 8.00 s for the baseline, 7.41 s for C, 8.29 s for T and 7.89 s for both. The VM's timings varied considerably. Use the simulated instruction reductions to compare compiler work. They do not predict a proportional improvement in seconds. Native hardware counters were unavailable. No other backend was evaluated.
