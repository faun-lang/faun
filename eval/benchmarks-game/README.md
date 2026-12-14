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

The ratchet measures these programs as part of its suite; see
[eval/RATCHET.md](../RATCHET.md). `eval/ratchet/standings.md` holds them
beside C on every target. `md5` is no game program: it hashes standard
input in 64 KiB chunks, beside a streaming C twin with the same read size.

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

`eval/ratchet/standings.md` has each program beside C, measured again after
each merge. What the slow ones wait on:

- **Lists rebuilt where C writes in place:** fannkuch-redux flips a
  permutation by destructuring it and building it again, where C swaps in
  an array.
- **`Map` against a tuned hash table:** k-nucleotide builds a string of
  each run of bases and counts it into Faun's `Map`, where C's khash
  counts a number the bases spell, in place.
- **`Int` against GMP:** pidigits' arithmetic is Faun's own, against
  hand-tuned assembly.
