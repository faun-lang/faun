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
- **Formats:** [roman](roman/README.md), [sha1](sha1/README.md)
- **Text:** [html](html/README.md), [regex](regex/README.md),
  [template](template/README.md)
- **Programs:** [ansi](ansi/README.md), [dns](dns/README.md) (looking up
  names), [http](http/README.md) (a server and a client),
  [https](https/README.md) (a client for encrypted requests),
  [poller](poller/README.md) (waiting for several things at once),
  [save](save/README.md) (replacing a file),
  [websocket](websocket/README.md)
- **Games:** [chess](chess/README.md)
- **Windows and sound:** [pixels](pixels/README.md) (runs a pure program in a
  window), [pulse](pulse/README.md) (plays sound on Linux),
  [wayland](wayland/README.md) (opens a window on Linux)

Some libraries have repositories of their own:
[base64](https://github.com/faun-lang/base64),
[clap](https://github.com/faun-lang/clap) (command lines),
[datetime](https://github.com/faun-lang/datetime),
[flate](https://github.com/faun-lang/flate) (DEFLATE, gzip and zip),
[hashes](https://github.com/faun-lang/hashes) (digests and checksums),
[json](https://github.com/faun-lang/json),
[md5](https://github.com/faun-lang/md5),
[numbers](https://github.com/faun-lang/numbers),
[parser](https://github.com/faun-lang/parser),
[png](https://github.com/faun-lang/png),
[postgres](https://github.com/faun-lang/postgres) (a database client),
[proptest](https://github.com/faun-lang/proptest) (property testing),
[sha256](https://github.com/faun-lang/sha256) and
[tls](https://github.com/faun-lang/tls) (encrypted connections).
Here, `https` depends on `tls`, and the tests of `heap`, `select`, `strings` and
`trie` on `proptest`.
