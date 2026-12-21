# Comparing compilers

```sh
just compare                         # this checkout against origin/main
just compare HEAD~3 v0.1.0           # any two revisions or checkouts
just compare --only count            # the programs whose names hold `count`
```

`just compare` builds both compilers, has each build every program here for
three targets, runs what they built, and prints how the candidate's measures
differ from the incumbent's. Only a program that fails, or prints something
other than the incumbent's, fails the run. Whether the rest is worth having is
for you to judge.

It measures the compiler against itself. How Faun compares with other
languages is measured in
[faun-lang/benchmarks](https://github.com/faun-lang/benchmarks).

## The programs

- [`workloads`](workloads) are small whole programs: kernels, round trips
  through the example libraries, and four from the benchmarks game.
- [`probes`](probes) each show one behaviour of the compiler, written the way
  one naturally would. Probes named `family-spelling`, such as `count-fold`
  and `count-filter`, write one computation several ways. The report lists the
  families whose spellings are furthest apart, since a natural spelling that
  loses an optimization is the compiler's to fix.

Each is one file whose header gives the size to run it at on each target, on a
`# Sizes:` line, or `# Input sizes:` where the program reads that many random
bytes. A file without the line is not measured.

## The measures

Lower is better in each. All but the marked ones are exact, so a busy machine
is fine.

| Metric  | x86-64 Linux                        | wasm32 WASI   | 6502 sim65    |
| ------- | ----------------------------------- | ------------- | ------------- |
| speed   | instructions (within 1e-5)          | fuel          | cycles        |
| memory  | peak resident KiB                   | bytes touched | bytes written |
| size    | image bytes                         | module bytes  | image bytes   |
| compile | compiler's instructions (within 2%) | the same      | the same      |

Changes within the noise, and memory within 16 KiB (128 bytes on the 6502),
count as none. A 6502 image too large for the machine counts by where it would
end. Where the kernel does not let a process count instructions, as in many
containers, the x86-64 speed and compile columns are empty.

Instructions are not seconds. A `rep movs` or a `memory.copy` counts as one
however long the copy, and fewer instructions can form a longer dependency
chain. Before trusting a gain of a few percent on x86-64, time it on a quiet
machine.

## Choosing an optimization

Start with a hot loop and ask what a good hand-written version would leave
out. Prefer removing a traversal, a copy or a large live buffer to tuning
instruction placement.

```sh
faun census --code -o code.json "$p" -- 1000000   # operations executed, by function
faun census -o heap.json "$p" -- 1000000          # allocations and lifetimes
faun emit barb "$p"                               # repeated traversals
faun emit machine "$p"                            # copies and checks in loops
```

Put the rule at the [earliest tier](../docs/architecture.md#where-a-pass-belongs)
that has the facts, reusing an existing analysis if there is one, and check
that the work is gone at the next tier. Test a program that must stay as it was
as well as one that improves. [FINDINGS.md](FINDINGS.md) says what has been
tried, and what each rejected idea would need.

None of these is an improvement: recognizing a program here by its name, text
or input; an answer computed in advance for the sizes measured; a check, an
error or a release of memory dropped; or a program changed to flatter a change.
