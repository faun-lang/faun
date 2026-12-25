# sha1

SHA-1 for the protocols that name it, such as the
[WebSocket](../websocket/README.md) handshake and Git. A message is hashed
whole, or in pieces as it arrives.

**Do not choose it for anything new.** Two messages with the same digest can
be made on purpose, so it proves nothing about who wrote a message or whether
it was changed. Use [SHA-256](https://github.com/faun-lang/sha256).

## Decisions

- **A digest is a `List(U8)`,** since what uses SHA-1 goes on to encode it:
  `Str.hex` writes it as `sha1sum` does.
- **It follows the standard's own description,** one block of 64 bytes at a
  time.

## Example

[`examples/basic.fn`](examples/basic.fn) prints the digest of its standard
input.
