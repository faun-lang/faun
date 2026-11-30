# flate

Compress and decompress raw DEFLATE, zlib streams and basic gzip streams in
memory.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    flate: "../src/flate"
  }
}

import flate {Level, deflate, inflate, zlib_compress, zlib_decompress}

expect inflate(deflate("hello".to_utf8(), Level.default)) == Ok("hello".to_utf8())
expect zlib_decompress(zlib_compress("hello".to_utf8(), Level.default)) ==
  Ok("hello".to_utf8())
```

Use matching functions for each container. The zlib and gzip readers check the
advertised checksum; raw DEFLATE has no wrapper checksum. `inflate` ignores
bytes after the final block; use `inflate_from` when you need the end offset.
Use the [gzip library](../gzip/README.md) to read or write member metadata.

## Examples

- [`gzip.fn`](examples/gzip.fn): Compress or decompress raw, zlib and gzip streams on standard input.

[API source](src/flate.fn).
