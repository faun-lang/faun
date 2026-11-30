# md5

Compute an MD5 digest in one call or feed a message a piece at a time.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    md5: "../src/md5"
  }
}

import md5 {Md5, md5_hash}

expect Str.hex(md5_hash("abc".to_utf8())) == "900150983cd24fb0d6963f7d28e17f72"
expect Md5.empty.update("a".to_utf8()).update("bc".to_utf8()).digest() ==
  md5_hash("abc".to_utf8())
```

Use MD5 only for compatibility with formats that require it. It cannot protect
against tampering. For a modern digest use [sha256](../sha256/README.md); a
digest alone does not authenticate a message.

## Examples

- [`basic.fn`](examples/basic.fn): Hash bytes from standard input.

[API source](src/md5.fn).
