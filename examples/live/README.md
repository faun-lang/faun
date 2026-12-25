# A room

A program that does many things at once, each written as if it were the only one.
People talk from a web page, over TCP, or where the server was started. The page also
looks into the Mandelbrot set, drawn on every processor.

```bash
cd examples/live && faun run live.fn
```

It compiles for about 6 seconds, and says where it listens when it is ready. Open
<http://127.0.0.1:8080> twice, run `nc 127.0.0.1 8081` in another terminal, and type
where the server runs. Click the fractal, and click again before it is done. Then press
Ctrl-C while it draws.

| What                                  | Where        | With                                            |
| ------------------------------------- | ------------ | ----------------------------------------------- |
| All that goes on, until Ctrl-C        | `live.fn`    | `first!`, `both!`, `each_at_once!`              |
| HTTP, and files from the disk         | `web.fn`     | `Conversation` of the HTTP library              |
| A WebSocket                           | `page.fn`    | five loops for each page, one of which writes   |
| Tiles on every processor              | `page.fn`    | `cores.run!` in `each_at_once!`                 |
| A new look that ends the last one     | `page.fn`    | `first!` with `read_when!`                      |
| Hashes on every processor             | `web.fn`     | `cores.map!`, at `/files`                       |
| Standard input and output, TCP        | `lines.fn`   | the same loops as over a WebSocket              |
| Random names                          | `names.fn`   | `entropy`, and a pure function of its bytes     |
| A log that is synced to the disk      | `journal.fn` | `workers.with_worker!`                          |
| A request to itself, every 2 seconds  | `pulse.fn`   | `sleep!` and `fetch_with!`                      |
| Closing without losing the last words | `goodbye.fn` | `finish_within!`                                |
| What everyone shares                  | `room.fn`    | an ordinary value in `with_shared!`             |
| A channel between tasks               | `queue.fn`   | a shared list, in 20 lines                      |

Two kinds of thing go on at once here:

- **What waits takes turns.** Every loop runs on one thread, and another goes on only
  where one waits. So a change of the room is never seen half made, and nothing is locked.
- **What computes runs at once.** `render` and `sha1` are pure, so they cannot wait, and it
  makes no difference where they run.

A thread with effects of its own is for what the system cannot wait for in turns, such as
`fsync`. It shares nothing, and values reach it through a channel.

Nothing here outlives the call that started it. `live!` returns once every loop has ended,
so closing what they used is the next line.
