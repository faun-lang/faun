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
import http {Request, Response, serve!}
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

On x86-64 Linux, `wrk -t1 -c100 -d10s` against `hello.fn` and a minimal
single-threaded C `epoll` server answering the same bytes, both kept alive:

|                  | requests per second |
| ---------------- | ------------------- |
| C                | 309,000 to 311,000  |
| Faun, `hello.fn` | 133,000 to 139,000  |

That is about 44% of C. Resident memory stayed under a megabyte through
some two million requests. Ten
thousand idle keep-alive connections are held at once, a new client is
answered in under half a millisecond meanwhile, and all ten thousand are
closed by the idle timeout. They cost some 20 KB each, and the heap settles
at 512 MB after two rounds of them rather than growing: both are the
runtime allocator's, and the next things to look at.

## Limits

- Bodies are read to their `Content-Length`; chunked requests are refused,
  and a request head over 64 KiB is malformed.
- Linux only: the poller is `epoll`, and WASI preview 1 cannot listen.
- One thread: a slow `respond` delays every connection.
