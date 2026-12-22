# poller

Wait on many connections, datagrams, timers and windows at once.

A program adds a source, such as `Receive` on a stream, with a value of its own. The
poller returns an event with that value once the source is done. It
is ordinary Faun over the host's `Watcher`, with no access a program does not have,
and needs a target with sockets.

## Decisions

- **A poller owns each socket it waits on,** and its event returns the socket, so
  nothing else can use one meanwhile. A window it only watches: its event says that
  the window may have events, and the program reads them. Closing a poller closes
  what it still owns.
- **A read fills a list the program passes and gets back,** so one buffer serves a
  connection for its life.
- **Sockets take turns.** Each ready one does one operation and then goes behind the
  others, and the system is asked regularly what else is ready. A client that never
  stops sending delays nobody.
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
