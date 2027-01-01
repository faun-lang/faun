# https

Send an HTTP request to a server that proves who it is.

```ruby ignore
server = {address: {ip, port: 443}, name: "example.org", trust: mozilla_trust}
fetch!(host, server, request_to(Get, "/"))
```

This joins the [http](../http/README.md) library, which writes the request and
reads the response, to [tls](https://github.com/faun-lang/tls), which encrypts
them. Its README says what it supports and what it does not check.

`fetch!` limits the time for the connection, the handshake and the response
together. The caller finds the server's address, for which there is the
[dns](../dns/README.md) library. A program that calls its own servers can trust
their authority's certificate with `Trust.from_pem`.

## Example

- [`get.fn`](examples/get.fn): Print what an HTTPS server returns for a path.

[API source](src/https.fn).
