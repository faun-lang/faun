# poller

Wait on many connections, datagrams, timers and windows at once.

A program adds a source, such as `Receive` on a stream, with a value of its own. The
poller returns an event with that value when the source has finished. It is ordinary
Faun over the host's `Watcher`, so it can do only what any program can, and it needs
a target with sockets.

## Decisions

- A poller owns each socket that it waits on, and returns the socket with its event,
  so the program cannot use one while the poller waits on it. Closing a poller closes
  the sockets that it still owns. It does not own a window: the event says that the
  window may have events, and the program reads them.
- A read fills a list that the program passes, and the event returns the list, so a
  connection can use one buffer for all of its reads.
- Sockets take turns. Each ready one does one operation and then goes behind the
  others, and the poller regularly asks the system what else is ready. A client that
  sends without a pause does not keep the others waiting for long.
- `Send` finishes when every byte is sent, however few the system takes at a time.
  `Receive` finishes when there are any bytes.
- When a listener cannot accept a connection because no descriptors are left, it tries
  again after a short time. Trying again at once would use the whole processor.
- The next step is a pure function of what the system has reported, in
  [`polling.fn`](src/polling.fn), so its `expect` lines test different orders of
  events without a socket.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends, until Ctrl-C.
- [`knock`](../pixels/examples/knock): Light a window when something connects.

[API source](src/poller.fn).
