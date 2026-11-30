# Example libraries

These Faun packages live alongside the compiler. Each README shows how to
use its API and links to runnable programs in the checkout. The snippets
assume the dependency is already named in `package.uses`. See
[packages and imports](../../../../notes/forms/modules.md) for dependency setup.

| Library                                  | What it does                                                                                             |
| ---------------------------------------- | -------------------------------------------------------------------------------------------------------- |
| [ansi](ansi/README.md)                   | Build ANSI terminal styling and cursor controls without assembling escape sequences by hand.             |
| [chess](chess/README.md)                 | FEN positions, legal moves and perft.                                                                    |
| [clap](clap/README.md)                   | Parse a command line into a typed record and generate help from the same option declarations.            |
| [combinatorics](combinatorics/README.md) | Generate permutations, combinations and Cartesian powers of a list.                                      |
| [crc](crc/README.md)                     | CRC-32 and Adler-32.                                                                                     |
| [flate](flate/README.md)                 | Compress and decompress raw DEFLATE, zlib streams and basic gzip streams in memory.                      |
| [graph](graph/README.md)                 | Build directed and undirected graphs and run walks, connectivity and shortest-path algorithms.           |
| [gzip](gzip/README.md)                   | Read and write gzip members and metadata.                                                                |
| [heap](heap/README.md)                   | Use a binary min-heap as a priority queue: the smallest key comes out first.                             |
| [html](html/README.md)                   | Build HTML values with named element and attribute constructors and escape text on rendering.            |
| [json](json/README.md)                   | JSON parsing and typed codecs.                                                                           |
| [leftist](leftist/README.md)             | Use a persistent min-heap with a merge operation for combining priority queues.                          |
| [lru](lru/README.md)                     | Keep a small, bounded cache and evict the least recently used entry when it fills.                       |
| [md5](md5/README.md)                     | Compute an MD5 digest in one call or feed a message a piece at a time.                                   |
| [memoize](memoize/README.md)             | Reuse results of pure computations in a memo table you pass explicitly.                                  |
| [parser](parser/README.md)               | Parse bytes with an explicit cursor, or apply the same sequence of reads to every chunk.                 |
| [png](png/README.md)                     | PNG decoding and encoding.                                                                               |
| [proptest](proptest/README.md)           | Test a property against reproducible generated inputs and shrink the first counterexample.               |
| [random](random/README.md)               | Draw repeatable pseudorandom numbers, choose from a list or shuffle it with PCG32.                       |
| [rational](rational/README.md)           | Work with exact fractions using arbitrary-width numerators and denominators.                             |
| [roman](roman/README.md)                 | Read and write canonical Roman numerals from 1 through 3,999.                                            |
| [select](select/README.md)               | Find ranked elements without sorting the whole list, or use the sibling sorting helpers.                 |
| [sha256](sha256/README.md)               | One-shot and incremental SHA-256.                                                                        |
| [strings](strings/README.md)             | Find patterns and compare sequences of bytes, Unicode scalars, or any equatable elements.                |
| [template](template/README.md)           | Compile small HTML templates into Faun source that can be type-checked with the rest of the application. |
| [trie](trie/README.md)                   | Store string keys and look up all keys under a prefix, or all stored prefixes of a string.               |
| [unionfind](unionfind/README.md)         | Track connected components over a fixed range of integer IDs with a disjoint-set forest.                 |

Public API comments start with what the function returns or does. Put
ordering, units, errors, and other caller-visible details next. Use a nearby
`expect` for behavior that benefits from an executable example. Keep the
README focused on the first use and leave implementation details in the source.
