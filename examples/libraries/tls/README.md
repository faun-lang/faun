# TLS

Encrypted connections to servers that prove who they are. This is the client's side of
TLS 1.3 (RFC 8446), written in Faun down to the arithmetic, so a program that calls an
HTTPS server needs nothing from its host but a socket, a clock and random bytes.

```ruby ignore
# An HTTPS request, with `https`, `http` and `roots`.
server = {address: {ip, port: 443}, name: "example.org", trust: mozilla_trust}
fetch!(host, server, request_to(Get, "/"))

# Any other protocol, over a stream that the program opened.
with_tls!(host, stream, {name, trust, protocols: []}, |tls| (
  tls.write!(stream, "PING\r\n".to_utf8())?
  tls.read_some!(stream, 4096)
))
```

The folder has three packages. [`tls`](src/tls.fn) is the protocol and `with_tls!`.
[`https`](https/src/https.fn) joins it to the [http](../http/README.md) library.
[`roots`](roots/src/roots.fn) contains the certificates of the authorities that Mozilla
trusts. A program that calls its own servers can leave `roots` out and pass
`Trust.from_pem` its own authority's certificate.

## Decisions

- `ClientConnection` is a value, as in `http`. It takes the bytes that arrived and
  returns events and the bytes to send. The time and the random bytes are arguments, so
  the tests replay conversations that were recorded with OpenSSL, split at every place.
- Only TLS 1.3 is offered. Older versions need a second handshake, key exchange and record
  format, and have most of the known attacks. A server without TLS 1.3 gives
  `Failed(Alerted(ProtocolVersion))`.
- No setting turns the certificate checks off. A server with a certificate that it signed
  itself can be reached by trusting that certificate.
- A stream that ends before the server says so is `Failed(Truncated)`. Otherwise someone
  on the network could cut a response short, and a body without a length would look
  complete.
- `with_tls!` lends a session to a function, and each method is also passed the stream. The
  program still owns the stream, and closes it. One task can read from a session while
  another writes to it.
- The time limit is the caller's: put `with_tls!` in `MonotonicClock.within!`. `fetch!`
  does this for the connection, the handshake and the response together.
- The certificates are part of the program, since a host does not say where a system keeps
  its own. A program built long ago does not learn of new authorities, or of those that
  Mozilla has removed.

## What it supports

- Ciphers: AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305
- Key exchange: X25519 and P-256
- Certificates: RSA, ECDSA P-256 and ECDSA P-384

## Limits

- The code has not been audited. The time that an operation takes can depend on the
  secret keys, so someone who can measure it closely might learn them.
- A certificate that its authority revoked is still accepted until it expires.
- There is no server's side, no client certificate and no resumption of an earlier
  session.
- The caller finds the server's address. The [dns](../dns/README.md) library can look it
  up.
- `with_tls!` needs a host with tasks: x86-64 Linux or macOS. `ClientConnection` runs
  anywhere.

## Tests

The cryptography agrees with [Wycheproof](https://github.com/C2SP/wycheproof)'s vectors for
everything listed above. The certificate checks were compared with
[x509-limbo](https://github.com/C2SP/x509-limbo). They accept some certificates that it
rejects for their form, such as one without a key identifier. They reject a few valid
ones that come with more certificates than the library reads.

## Example

- [`get.fn`](https/examples/get.fn): Print what an HTTPS server returns for a path.

The certificates in `roots` are under the [Mozilla Public License 2.0](roots/LICENSE).
