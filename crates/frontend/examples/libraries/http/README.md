# HTTP

HTTP/1.1 as values, and a server that runs them. `parse` turns the bytes a
connection has delivered into a `Request` (or says more must come), and
`encode` turns a `Response` into bytes; neither does any input or output,
so the protocol is tested without a network. `serve!` is the runner: one
`epoll` loop on Linux, every connection held in a poller's custody, kept
alive between requests and closed after ten idle seconds, and each request
answered by a pure function you write, with your state threaded through it.

The snippet assumes `http` is declared in `package.uses`.

```ruby ignore
import http {Request, Response, Method.*, serve!}
import std.host {Host, Ip}

main! : Host -> []
main!(host) -> (
  status = serve!(host, {ip: Ip.loopback, port: 8080}, 0, count)
  host.exit!(status)
)

# The number of requests so far, and a page saying it.
count : (Nat, Request) -> (Nat, Response)
count(seen, request) -> (seen + 1, {status: 200, headers: [("Content-Type", "text/plain")], body: "request ${seen + 1}: ${request.target}\n".to_utf8()})
```

- [`examples/hello.fn`](examples/hello.fn) answers every request with
  "Hello, world!", the response a minimal C `epoll` server answers in the
  benchmark below.
- [`examples/site.fn`](examples/site.fn) serves the files named on its
  command line from memory, `/` as `index.html`, and `/stats` as JSON
  counts: `cd examples/site && faun run ../site.fn -- 8080 index.html style.css`.

## Measured

On x86-64 Linux, `wrk -t1 -c100` against `hello.fn` and a minimal
single-threaded C `epoll` server answering the same bytes, both kept alive.
What each server does itself per request, outside the kernel, counted by
`perf stat` (which other load on the machine does not move):

|                     | instructions | cycles |
| ------------------- | ------------ | ------ |
| C                   | 620          | 980    |
| Faun, `hello.fn`    | 15,300       | 9,700  |
| Faun, first version | 40,200       | 21,600 |

The first version took about 44% of the C server's requests per second on
a quiet machine, the kernel's work dominating both. Since then the head is
parsed where it lies rather than as text split apart, a response is written
onto its own bytes rather than joined from lines, an operation's deadline is
kept with it and looked at in a sweep once the soonest has passed rather
than in a sorted map, and a descriptor stays registered with `epoll`, armed
for one report at a time, rather than added and removed for every
operation. What is left is mostly the runtime's allocating and freeing.

Resident memory stayed under a megabyte through some two million requests.
Ten thousand idle keep-alive connections are held at once, a new client is
answered in under half a millisecond meanwhile, and all ten thousand are
closed by the idle timeout. They cost some 20 KB each, and the heap settles
at 512 MB after two rounds of them rather than growing: both are the
runtime allocator's, and the next things to look at.

## Limits

- Bodies are read to their `Content-Length`; chunked requests are refused,
  and a request head over 64 KiB is malformed.
- Linux and macOS only: the poller is `epoll` on one and `kqueue` on the
  other, and WASI preview 1 cannot listen. On an M4 MacBook Air, `ab -k -c100`
  takes some 200,000 requests a second from `hello.fn`.
- One thread: a slow `respond` delays every connection.
