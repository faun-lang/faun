# HTTP

HTTP/1.1 as values, and a server that runs them. `parse` turns the bytes a
connection has delivered into a `Request` (or says more must come), and
`encode` turns a `Response` into bytes; neither does any input or output,
so the protocol is tested without a network. `serve!` is the runner: one
loop over the [poller](../poller/README.md), which owns every connection, kept
alive between requests and closed after ten idle seconds, and each request
answered by `route!`, a function you write, with your state threaded
through it. `route!` may be pure, or an effect that reads a file or writes
a log line, with what it needs held in the state.

The snippet assumes `http` is declared in `package.uses`.

```ruby ignore
import http {Request, Response, Method.*, serve!, text, json, not_found, param, request_to}
import std.host {Host, Ip}

main! : Host => []
main!(host) -> (
  (seen, status) = serve!(host, {ip: Ip.loopback, port: 8080}, 0, route)
  told = host.println!("stopped after ${seen} requests")
  host.exit!(status)
)

# The number of requests so far, and the answer to this one.
route : (Nat, Request) -> (Nat, Response)
route(seen, request) -> (seen + 1, answer(seen + 1, request))

answer : (Nat, Request) -> Response
answer(seen, {method: Get, segments: [], *}) -> text(200, "request ${seen}\n")
answer(_, request is {method: Get, segments: ["hello", name], *}) -> text(200, "${param(request, "greeting").ok_or("Hello")}, ${name}!\n")
answer(seen, {method: Get, segments: ["stats"], *}) -> json(200, "{\"requests\": ${seen}}")
answer(_, _) -> not_found

expect answer(1, request_to(Get, "/hello/ada?greeting=Hi")).body == "Hi, ada!\n".to_utf8()
```

A request's `path` is its target before any `?`, its `segments` the parts
between `/`s and its `query` the pairs after the `?`, each percent-decoded;
`header`, `param` and `form` read a header, a query parameter and the
fields of a form body. `text`, `html`, `json`, `bytes`, `not_found`,
`redirect` and `with_header` make a response, and `request_to` makes a
request for testing a route.

- [`examples/hello.fn`](examples/hello.fn) answers every request with
  "Hello, world!", the response a minimal C `epoll` server answers in the
  benchmark below.
- [`examples/site.fn`](examples/site.fn) serves the files beneath where it
  runs, reading each as it is asked for, `/` as `index.html`,
  `/hello/<name>` as a greeting and `/stats` as JSON counts:
  `cd examples/site && faun run ../site.fn -- 8080`.

## Measured

Against `hello.fn` and a minimal single-threaded C `epoll` server
answering the same bytes, both kept alive. Requests a second on x86-64
Linux under `wrk -t4 -c200`, where each server, not the load, is what runs
out:

|                  | requests a second | of C's |
| ---------------- | ----------------- | ------ |
| C                | 400,000           |        |
| Faun, `hello.fn` | 295,000           | 74%    |

On an M4 MacBook Air, `ab -k -c100`: 275,000 a second.

Each request costs both servers the same calls into the kernel, one `read`
and one `write`, and an `epoll_wait` for every fifty or so: the poller
registers each connection once, edge-triggered, and does an operation
whenever the kernel last said it would not wait. What Faun spends beyond
that is its own work, counted by `perf stat` under `wrk -t1 -c100`:

|                     | instructions |
| ------------------- | ------------ |
| C                   | 610          |
| Faun, `hello.fn`    | 11,800       |
| Faun, first version | 40,200       |

These were counted when the poller was part of the host, and held its sockets by
number in an array. As a library that owns them in a tree, it answers about 3% fewer
requests a second at 64 connections and some 10% fewer at a thousand, for about a
fifth more instructions.

Since the first version the head is parsed where it lies rather than as
text split apart, a response is written onto its own bytes rather than
joined from lines, an operation's deadline is kept with it and looked at in
a sweep once the soonest has passed rather than in a sorted map, and the
poller keeps one slot for each descriptor and registers it once. The
runtime keeps lists of free blocks of the sizes a program asks for, frees a
cell taken apart without counting its fields up and down again, and starts
a list of wide elements, such as a request's headers, smaller. What is left
is mostly the runtime's allocating and freeing, and the parsing.

Resident memory stayed under a megabyte through some two million requests.
Ten thousand idle keep-alive connections are held at once, a new client is
answered in under half a millisecond meanwhile, and all ten thousand are
closed by the idle timeout. They cost some 20 KB each, and the heap settles
at 512 MB after two rounds of them rather than growing: both are the
runtime allocator's, and the next things to look at.

## Limits

- Bodies are read to their `Content-Length`; chunked requests are refused,
  and a request head over 64 KiB is malformed.
- Linux and macOS only: WASI preview 1 cannot listen, and Windows has no sockets
  here yet.
- One thread: a slow `route!` delays every connection.
