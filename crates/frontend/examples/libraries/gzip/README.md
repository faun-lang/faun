# gzip

The gzip file format (RFC 1952) for Faun: bytes compressed into a gzip
file, with the name, time and comment a file carries in its header, and a
gzip file read back, every member of it, as `gunzip` reads one. `gzip -d`
reads what it writes, and it reads what `gzip` writes.

The API and its `expect` examples are in [`src/gzip.fn`](src/gzip.fn).
Compression is the [flate](../flate/README.md) library's, and the CRC-32
is the [crc](../crc/README.md) library's.

## Decisions

- **A file of several members reads as one,** as `cat a.gz b.gz` builds
  and `gunzip` reads. Each member can also be read with its header.
- **Zero bytes after the last member are padding,** which `gzip` ignores
  and so does the library. Any other trailing bytes are an error.
- **Reading checks everything the format allows:** the magic bytes, the
  method, the reserved flags, the header's CRC-16, and the trailer's
  CRC-32 and length. Each error is a tag named for its cause.
- **A name and a comment are bytes.** RFC 1952 says they are ISO 8859-1,
  and `gzip` writes them as the file system gives them.
- **A name or comment is cut at its first zero byte.** Each ends at a
  zero byte in the file, so a header that kept more could not be read
  back.
- **A header field that may be absent is read as a `Result`.** A time of
  zero means no time, as in the format.
- **The whole file is in memory,** compressed and read at once.

## Examples

[`examples/gzip.fn`](examples/gzip.fn) compresses standard input.
[`examples/gunzip.fn`](examples/gunzip.fn) reads it back, and with
`--list` prints each member's length, time, system, name and comment.

```sh
printf hello | faun run examples/gzip.fn -- --name hello.txt | gzip -dc
printf hello | gzip -c | faun run examples/gunzip.fn
```

## License

[Zero-Clause BSD](../../../../../LICENSE), as Faun is.
