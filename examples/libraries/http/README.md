# HTTP

HTTP/1.1 as values, and a server and a client that run them over the
[poller](../poller/README.md).

The API and its `expect` examples are in [`src/`](src).

## Decisions

- **Each side of a connection is a value.** `ServerConnection` and
  `ClientConnection` take the bytes that arrived, however they were split, and
  return what those complete. They return the bytes to send and do no input or
  output, so every rule here is tested without a network, with each input split
  at every place.
- **Bodies arrive in pieces.** A program that writes its own loop can store an
  upload as it comes, or send a response before its size is known. `serve!` and
  `fetch!` gather whole bodies.
- **A server's connection reads one request at a time.** What a client sends
  ahead waits until the response is made, so responses are in order, one client
  cannot queue up work, and the bytes after a request are still untouched when
  another protocol takes over.
- **What two programs could read differently is rejected,** where RFC 9112
  allows a choice: a line feed alone, a folded header, differing lengths, a
  length beside chunks. A proxy and a server that disagree about where a
  request ends let one client's request hide in another's.
- **The connection writes how a body is delimited,** so a response cannot
  contradict itself. A header that would end its own line is an error and never
  sent.
- **A route is a function the program writes, with its state threaded through
  it.** It may be pure, and is tested by calling it with a request.
- **A request has a time to arrive in,** and not each read of it, so a client that
  sends a byte now and then cannot keep a connection.
- **A request costs the system one `read` and one `writev`.** A body is never
  copied to join its head.

## Another protocol on the same stream

A request that offers an upgrade is answered with `switch_protocols`, passed the
headers that the other library returns. It returns the bytes to send and those that
came after the request, and the program passes the stream's bytes to the other
library from then on. On the client, `Switched` says the same.

## Limits

- There is no TLS, and a client connects to an address, since the host does not
  look up names yet.
- A header's value that is not UTF-8 is read as ISO-8859-1.
- One thread: a slow route delays every connection.
- Linux and macOS only, as the poller is.

## Examples

- [`hello.fn`](examples/hello.fn): Return the same text for every request.
- [`site.fn`](examples/site.fn): Serve files, and count what was asked for.
