# HTTP

HTTP/1.1 as values, and a server that runs them.

The API and its `expect` examples are in [`src/`](src).

## Decisions

- **Parsing and encoding do no input or output.** Parsing takes the bytes
  a connection has delivered and returns a request, or says that more
  must come. Encoding turns a response into bytes. So the protocol is
  tested without a network.
- **The server is one loop over the [poller](../poller/README.md),** which
  owns every connection. A connection is kept alive between requests and
  closed after ten idle seconds.
- **A route is a function the program writes, with its state threaded
  through it.** It may be pure, or an effect that reads a file or writes
  a log line, with what it needs stored in the state. A route is tested
  by calling it with a request value.
- **A request costs the kernel one `read` and one `write`.** The poller
  registers each connection once, edge-triggered, and does an operation
  whenever the kernel last said it would not wait.
- **The poller is a library, not part of the host.** It owns its sockets
  in a tree, where the host stored them by number in an array. That costs
  a few percent of the requests a second.

## Limits

- Bodies are read to their `Content-Length`. Chunked requests are
  rejected, and a request head over 64 KiB is malformed.
- Linux and macOS only: WASI preview 1 cannot listen, and Windows has no
  sockets here yet.
- One thread: a slow route delays every connection.

## Examples

- [`examples/hello.fn`](examples/hello.fn) returns "Hello, world!" for
  every request. It was measured against a minimal C `epoll` server that
  returns the same bytes. What Faun spends beyond the C server is mostly
  the runtime's allocating and freeing, and the parsing.
- [`examples/site.fn`](examples/site.fn) serves the files beneath the
  directory it runs in:
  `cd examples/site && faun run ../site.fn -- 8080`.
