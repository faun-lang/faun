# The benchmarks game in Faun

Programs from the
[benchmarks game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/),
written as idiomatic Faun, each beside one of the game's own C programs:
an idiomatic one, single-threaded and plain, rather than the fastest. Each
writes the game's output, byte for byte.

The Faun programs are written as Faun is meant to be written, shortly and
plainly, not tuned for speed: where one is slow, the compiler is what is
to change. A run is counted down from where it starts, a sequence's runs
of bases are counted as the bases they are, and a line is written as it
is made, leaving buffering to the host.

| Program        | What it stresses                                     |
| -------------- | ---------------------------------------------------- |
| binary-trees   | making and freeing millions of small cells           |
| fannkuch-redux | short lists rebuilt in a tight walk                  |
| fasta          | a random generator, and writing output in batches    |
| k-nucleotide   | a `Map` under load, keyed by runs of bases           |
| mandelbrot     | `F64` arithmetic in a walk that leaves early         |
| n-body         | `F64` arithmetic on small records                    |
| pidigits       | `Int` arithmetic on numbers thousands of digits long |
| spectral-norm  | `F64` arithmetic over long lists                     |

Each folder holds `main.fn`, the game's C program as `main.c`, and the
game's output at a small size, which the tests hold the Faun program to.

For comparing compilers, see [RATCHET.md](../../../../RATCHET.md): `just eval`
scores a revision against main on every target, these programs among its
suite, and `ratchet/standings.md` holds them beside C there.

## Running

```console
$ just benchmarks-game
$ just benchmarks-game --only fasta --runs 5 --cpu 3
$ just benchmarks-game --game
```

Each program is built, checked against the game's output, and run
`--runs` times beside its C program, whose output at the measured size it
must equal. Sizes default to ones the whole set takes a minute or so at;
`--game` asks for the game's own.

## Supplemental MD5 benchmark

The MD5 program hashes standard input in 64 KiB chunks. The supplemental
runner checks the full digest against Python and reports median runtime,
peak RSS and executable size. From the repository root, run

```console
$ just bench 8 --only md5
```

Choose an available CPU in place of 8. To count Faun heap allocations from
startup through hex output, run the probe on a symbolized build. The probe
requires GDB on native x86-64 Linux.

```console
$ target/release/faun build --symbols crates/frontend/examples/benchmarks-game/md5/main.fn -o target/md5-profile
$ python3 crates/frontend/examples/benchmarks-game/md5/allocations.py target/md5-profile
```

The probe checks the digest and requires zero heap calls for each input,
including the 55-byte tail that fits in one final block, the 56-byte tail
that needs two, and inputs spanning several reads.

The streaming C comparison uses the same 64 KiB read size and prints the
same lowercase digest and newline. Build it with the locked shell's GCC
and compare both digests on the same file.

```console
$ nix develop -c gcc -std=c11 -O3 -fomit-frame-pointer -s crates/frontend/examples/benchmarks-game/md5/main.c -o target/md5-c
$ target/md5-c < input.dat
$ target/md5-profile < input.dat
```

The game's programs supply the promotion scores.

## Scoring

As the game scores programs:

- **Time:** the lowest elapsed time of the runs.
- **Memory:** the peak resident memory, read when the program is waited
  for.
- **Source:** comments removed, each run of white space made one space,
  and gzip at its lowest level: the compressed bytes.

## The C programs

| Program        | The game's program       | Why it                           |
| -------------- | ------------------------ | -------------------------------- |
| binary-trees   | gcc #1, Kevin Carson     | `malloc` and `free` per node     |
| fannkuch-redux | gcc #1, Joseph Piché     | a plain port of the Java one     |
| fasta          | gcc #8, Drake Diedrich   | "simple, idiomatic C", its words |
| k-nucleotide   | gcc #1, Jeremy Zerfas    | the game's only C program        |
| mandelbrot     | gcc #8, Greg Buchholz    | plain loops, no vectors          |
| n-body         | gcc #1, Christoph Bauer  | plain structs and loops          |
| pidigits       | gcc #1, Mr Ledrug        | GMP, as C has no big numbers     |
| spectral-norm  | gcc #8, Sebastien Loisel | plain loops                      |

Every one is built with `-O3 -fomit-frame-pointer`; the game's own flags
vary a little by program and name its machine. k-nucleotide is built
without OpenMP, so its `#pragma omp` lines do nothing and it runs on one
thread, with `khash.h` from [klib](https://github.com/attractivechaos/klib),
under the MIT license, beside it. pidigits writes no last line where the
count of digits is no multiple of ten, which the game never asks for, so
at the size checked only Faun's is held to the game's output. The game's
programs are under its [revised BSD license](LICENSE).

## Results

`ratchet/standings.md` has each program beside C, measured again after
each merge. What the slow ones wait on:

- **Lists rebuilt where C writes in place:** fannkuch-redux flips a
  permutation by destructuring it and building it again, where C swaps in
  an array.
- **`Map` against a tuned hash table:** k-nucleotide builds a string of
  each run of bases and counts it into Faun's `Map`, where C's khash
  counts a number the bases spell, in place.
- **`Int` against GMP:** pidigits' arithmetic is Faun's own, against
  hand-tuned assembly.
