# Example libraries

These Faun packages live alongside the compiler. Each README says what the
library is for and why it is shaped as it is. The API and its examples are
the `expect` lines in the library's source, which the tests run. See
[packages and imports](../../docs/language/forms/modules.md) for dependency
setup.

Libraries that other repositories use live in repositories of their own,
and a package depends on one by the URL of a release's bundle, which each
release's notes give: [base64](https://github.com/faun-lang/base64),
[json](https://github.com/faun-lang/json),
[md5](https://github.com/faun-lang/md5) and
[sha256](https://github.com/faun-lang/sha256). Nothing in this repository
depends on them, so a change to the language needs no release of theirs
first; each builds the compiler at a commit it names, as
[advent-of-code](https://github.com/faun-lang/advent-of-code) does.

- [ansi](ansi/README.md): Build ANSI terminal styling and cursor controls
  without assembling escape sequences by hand.
- [chess](chess/README.md): FEN positions, legal moves and perft.
- [clap](clap/README.md): Parse a command line into a typed record and
  generate help from the same option declarations.
- [crc](crc/README.md): CRC-32 and Adler-32.
- [datetime](datetime/README.md): Dates, times, spans and time zones after
  Rust's Jiff, with TZif zones, gaps and folds, and RFC 3339 and strftime
  text.
- [flate](flate/README.md): Compress and decompress raw DEFLATE, zlib streams
  and basic gzip streams in memory.
- [graph](graph/README.md): Build directed and undirected graphs and run
  walks, connectivity and shortest-path algorithms.
- [gzip](gzip/README.md): Read and write gzip members and metadata.
- [heap](heap/README.md): Use a binary min-heap as a priority queue: the
  smallest key comes out first.
- [html](html/README.md): Build HTML values with named element and attribute
  constructors and escape text on rendering.
- [leftist](leftist/README.md): Use a persistent min-heap with a merge
  operation for combining priority queues.
- [lru](lru/README.md): Keep a small, bounded cache and evict the least
  recently used entry when it fills.
- [memoize](memoize/README.md): Reuse results of pure computations in a memo
  table you pass explicitly.
- [orderbook](orderbook/README.md): Match limit orders by price, then time,
  as an exchange's matching engine does.
- [parser](parser/README.md): Parse bytes with an explicit cursor, or apply
  the same sequence of reads to every chunk.
- [png](png/README.md): PNG decoding and encoding.
- [poller](poller/README.md): Wait on many connections and timers at once.
- [proptest](proptest/README.md): Test a property against reproducible
  generated inputs and shrink the first counterexample.
- [random](random/README.md): Draw repeatable pseudorandom numbers, choose
  from a list or shuffle it with PCG32.
- [rational](rational/README.md): Work with exact fractions using
  arbitrary-width numerators and denominators.
- [regex](regex/README.md): Match, find, count, replace and split by
  regular expressions in linear time, by derivatives and a lazy DFA, with
  intersection and complement.
- [roman](roman/README.md): Read and write canonical Roman numerals from 1
  through 3,999.
- [select](select/README.md): Find ranked elements without sorting the whole
  list, or use the sibling sorting helpers.
- [strings](strings/README.md): Find patterns and compare sequences of bytes,
  Unicode scalars, or any equatable elements.
- [template](template/README.md): Compile small HTML templates into Faun
  source that can be type-checked with the rest of the application.
- [trie](trie/README.md): Store string keys and look up all keys under a
  prefix, or all stored prefixes of a string.
- [unionfind](unionfind/README.md): Track connected components over a fixed
  range of integer IDs with a disjoint-set forest.

The [style guide](../../docs/development/STYLE.md) has the conventions for
a library's names, documentation comments and README.
