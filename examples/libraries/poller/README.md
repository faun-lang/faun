# poller

Wait on many connections, datagrams, timers and windows at once.

```ruby ignore
(poller, added) = poller.add_stream!(stream)
stream = added?
poller.add!(Receive({stream, onto: [], most: 4096, within: idle}, value))
```

A program gives the poller a socket and has an id for it. It adds a source, such as
`Receive`, with a value of its own, and the poller returns an event with that value
once the source is done. It is ordinary Faun over the host's `Watcher`, with no
access a program does not have, and needs a target with sockets.

## Decisions

- **A poller owns a socket until the program closes it.** An `Id(TcpStream)` is a plain
  value to copy, compare and use as a key, and says what it is of, so a listener
  cannot be received on. A window it only watches: its event says that the window may
  have events, and the program reads them. Closing a poller closes what it still
  owns. Anything else a target can watch belongs with windows, unless its bytes should
  take turns with the sockets'.
- **One source receives on a connection while others send.** Each `Send` waits for the
  one before, so a program can send whenever it has something. Their events come in
  order, so it can count what still waits, and should where a client may be slow. Once
  one fails, those after it are cancelled, as a part of it may have been sent. A second
  `Receive` fails with `Error(Busy)`, since nothing says which of the two would have
  what came.
- **Closing a socket forgets what waits on it,** with no event, so a program can drop
  what it knows of a client at once. A source on one that is closed fails with
  `Error(Closed)`: an id counts the sockets its slot had before, so it never names the
  next. The checker cannot see a socket that a program forgets to close, which stays
  open until the poller closes.
- **A read fills a list the program passes and gets back,** so one buffer serves a
  connection for its life. A connection that has sent nothing has none.
- **Everything takes turns.** Each ready socket does one operation and then goes
  behind the others, as do timers and sources that failed to start, and the system
  is asked regularly what else is ready. Neither a client that never stops sending
  nor a connection that fails at once delays anything else. Only a cancelled source
  comes first.
- **`Send` ends once every byte is sent,** however few the system takes at a time, and
  `Receive` once there are any.
- **A listener with no descriptors left for a connection tries again shortly,** rather
  than at once, which would use the whole processor.
- **What to do next is a pure function** of what the system has said, in
  [`polling.fn`](src/polling.fn), so its examples test each order of events without
  a socket.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends, until Ctrl-C.
- [`knock`](../pixels/examples/knock): Light a window when something connects.

[API source](src/poller.fn).
