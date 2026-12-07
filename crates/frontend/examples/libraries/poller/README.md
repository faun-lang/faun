# poller

Wait on many connections and timers at once.

A poller owns each socket it waits on, and its event gives the socket back, so
nothing else can use one meanwhile. Closing a poller closes what it still owns. It
is ordinary Faun over the host's `Watcher`, with no access a program does not have,
and needs a target with sockets.

## Usage

The snippet assumes `poller` is declared in `package.uses`.

```ruby ignore
import std.host {Host}
import poller {Poller, Source.*, Event.*, Next.*}

waiting = poller.add!(Receive(stream, 4096, Duration.of_secs(10), "request"))
next = waiting.wait!()
```

`next` is `Fired(poller, event)`, or `Empty(poller)` where nothing is left to wait
on. An event carries the value its source was added with.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends, until Ctrl-C.

[API source](src/poller.fn).
