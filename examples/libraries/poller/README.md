# poller

Wait on many connections, timers and windows at once.

A poller owns each socket it waits on, and its event gives the socket back, so
nothing else can use one meanwhile. A window it only watches: its event says that the
window may have events, and the program reads them. Closing a poller closes what it still owns. It
is ordinary Faun over the host's `Watcher`, with no access a program does not have,
and needs a target with sockets.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends, until Ctrl-C.
- [`knock`](../pixels/examples/knock): Light a window when something connects.

[API source](src/poller.fn).
