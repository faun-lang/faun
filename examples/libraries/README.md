# Example libraries

Each folder is a [package](../../docs/language/modules.md#packages). Its README
gives its purpose and the reasons for its design. The `expect` lines in its
source are its examples and tests.

- **Data structures:** [graph](graph/README.md), [heap](heap/README.md),
  [leftist](leftist/README.md) (a heap that merges), [lru](lru/README.md),
  [trie](trie/README.md), [unionfind](unionfind/README.md)
- **Algorithms:** [memoize](memoize/README.md),
  [orderbook](orderbook/README.md), [random](random/README.md),
  [select](select/README.md) (ranked elements and sorting),
  [strings](strings/README.md) (searching)
- **Formats:** [roman](roman/README.md)
- **Text:** [html](html/README.md), [regex](regex/README.md),
  [template](template/README.md)
- **Programs:** [ansi](ansi/README.md), [clap](clap/README.md) (command
  lines), [http](http/README.md) and [poller](poller/README.md) (servers),
  [proptest](proptest/README.md)
- **Games:** [chess](chess/README.md)
- **Windows:** [pixels](pixels/README.md) (runs a pure program in a window),
  [wayland](wayland/README.md) (opens a window on Linux)

Some libraries have repositories of their own:
[base64](https://github.com/faun-lang/base64),
[datetime](https://github.com/faun-lang/datetime),
[flate](https://github.com/faun-lang/flate) (DEFLATE, gzip and zip),
[hashes](https://github.com/faun-lang/hashes) (digests and checksums),
[json](https://github.com/faun-lang/json),
[md5](https://github.com/faun-lang/md5),
[numbers](https://github.com/faun-lang/numbers),
[parser](https://github.com/faun-lang/parser),
[png](https://github.com/faun-lang/png) and
[sha256](https://github.com/faun-lang/sha256). Nothing here depends on them.
