# md5

Compute an MD5 digest in one call or feed a message a piece at a time.

Use MD5 only for compatibility with formats that require it. It cannot protect
against tampering. For a modern digest use [sha256](../sha256/README.md); a
digest alone does not authenticate a message.

## Examples

- [`basic.fn`](examples/basic.fn): Hash bytes from standard input.

[API source](src/md5.fn).
