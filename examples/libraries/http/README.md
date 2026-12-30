# HTTP

HTTP/1.1 as values, and a server and a client that run them as
[tasks](../../../docs/tasks.md).

```ruby ignore
# Until Ctrl-C.
serve!(host, {ip: Ip.loopback, port: 8080}, |request| text(200, "Hello, world!"))

# With a state that the requests share.
with_shared!(0, |count| serve!(host, address, |request| (
  n = count.change!(|n| (n + 1, n + 1))
  text(200, "request ${n}\n")
)))

# On every processor, where the requests share nothing: `parallel`, a package beside this
# one, for a host with threads.
serve_in_parallel!(host, address, default_server_settings, route)

fetch!(host, address, request_to(Get, "/health"))
```

The API and its `expect` examples are in [`src/`](src), and
[`parallel/src/`](parallel/src/parallel.fn) serves on every processor.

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
- **A route is a function from a request to a response.** It may be pure, and is
  tested by calling it with a request. It may also wait, for a time or for another
  server, and the other clients go on meanwhile.
- **A connection is one conversation, written in order.** `Conversation` returns the next
  request and sends its response. `serve!` runs one in a task for each client, and a
  program that does more with a stream has the same two calls.
- **A stop loses no response that was begun.** Ctrl-C closes the connections that wait for
  a request, and lets a route and its response finish within their limits.
- **A request has a time to arrive in,** and not each read of it, so a client that
  sends a byte now and then cannot keep a connection. A response has a time for each
  part that the client takes, so a large one may take long.
- **A request costs the system one read and one write.** A body is never
  copied to join its head.

## Another protocol on the same stream

A request that offers an upgrade is answered with `switch_protocols!`, passed the
headers that the other library returns. It returns the bytes that came after the request,
and the program passes the stream's bytes to the other library from then on, as
[the room](../../live/web.fn) does. On the client, `Switched` says the same.

## Limits

- A server has no TLS. A client's requests are encrypted by [tls](../tls/README.md), which
  passes `exchange!` its own stream.
- A client connects to an address, since the host does not look up names yet.
- A header's value that is not UTF-8 is read as ISO-8859-1.
- A route that computes for long, or reads a file, delays the clients on its thread.
  `cores.run!` and `workers.run!` move such work to another.
- The server and the client need a host with tasks: x86-64 Linux or macOS. Only Linux has
  the threads that `parallel` needs. The protocol itself runs anywhere.
- On one core the server takes about a quarter fewer requests a second than one over the
  [poller](../poller/README.md), for the reasons in [the notes on
  tasks](../../../docs/tasks.md#limitations).

## Examples

- [`hello.fn`](examples/hello.fn): Return the same text for every request.
- [`site.fn`](examples/site.fn): Serve files, and count what was asked for.
