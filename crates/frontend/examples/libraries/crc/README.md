# crc

Checksums over bytes for Faun: CRC-32, as zlib, gzip, PNG and ZIP compute
it, and Adler-32, as zlib's container ends with. Each is computed for a
whole message at once, or a piece at a time.

The API and its `expect` examples are in [`src/crc.fn`](src/crc.fn).

## Which to use

CRC-32 is the default choice: it is what file formats and network
protocols check, and it catches every error burst of up to 32 bits.
Adler-32 is cheaper to compute but weak on short messages, whose sums
cover little of their range. Use it where a format requires it, as zlib's
does. Neither is a cryptographic hash. Each catches accidents, not
tampering: anyone can change a message and keep its checksum.

## Decisions

- **A checksum in progress is a value.** Taking in bytes returns a new
  one and leaves the old one unchanged. Reading the checksum changes
  nothing, so more bytes may follow.
- **A checksum can resume from a stored value,** such as one in a file's
  header, so only the bytes after it need reading.
- **CRC-32 reads eight bytes a step through eight tables of 256.** This
  is the slicing-by-8 algorithm zlib and Rust's `crc32fast` use when they
  have no vector instructions. The tables are built once a run.
- **Adler-32 sums 64-bit words,** reducing them only every 4 MB, not
  every 5552 bytes as zlib's 32-bit sums must.

zlib is several times faster at both, since it sums in vector registers.

## Example

[`examples/basic.fn`](examples/basic.fn) prints both checksums of its
standard input, in hex:

```sh
printf 123456789 | faun run examples/basic.fn
```

## License

[Zero-Clause BSD](../../../../../LICENSE), as Faun is.
