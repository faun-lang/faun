# HTTP

HTTP/1.1 requests and responses as values, and a server.

The API and its `expect` examples are in [`src/`](src).

## Decisions

- Parsing and encoding are pure, so they are tested without a network. Parsing
  takes the bytes that a connection has received, and returns a request or says
  that more bytes are needed. Encoding turns a response into bytes.
- The server is one loop over the [poller](../poller/README.md), which owns
  every connection. A connection stays open between requests, and is closed
  after ten idle seconds.
- A route is a function that the program writes. It takes the program's state
  and returns the next one. It can be pure, or an effect that reads a file or
  writes a log line, with what it needs stored in the state. A route is tested
  by calling it with a request value.
- A request takes one `read` and one `write` system call. The poller registers
  each connection once, edge-triggered, and tries an operation without asking
  first when the kernel last reported the connection as ready.
- The head and the body of a response are sent as two pieces and never joined,
  so a large body is not copied.

## Limits

- Bodies are read to their `Content-Length`. Chunked requests are
  rejected, and a request head over 64 KiB is malformed.
- Linux and macOS only: WASI preview 1 cannot listen, and Windows has no
  sockets here yet.
- One thread: a slow route delays every connection.

## Examples

- [`examples/hello.fn`](examples/hello.fn) returns "Hello, world!" for
  every request. It was measured against a minimal C `epoll` server that
  returns the same bytes. Most of the time that Faun takes beyond the C
  server goes to allocating and freeing memory, and to parsing.
- [`examples/site.fn`](examples/site.fn) serves the files in the
  directory where it runs:
  `cd examples/site && faun run ../site.fn 8080`.
