# poller

Wait on many connections and timers at once.

A poller owns each socket it waits on, and its event gives the socket back, so
nothing else can use one meanwhile. Closing a poller closes what it still owns. It
is ordinary Faun over the host's `Watcher`, with no access a program does not have,
and needs a target with sockets.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends, until Ctrl-C.

[API source](src/poller.fn).
