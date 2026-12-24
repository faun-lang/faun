# websocket

The WebSocket protocol, RFC 6455, for servers and clients: the opening
handshake, messages in frames, pings and the closing handshake. It is a value and
pure functions, and runs on every target.

```ruby ignore
(connection, events) = connection.receive(bytes)
pieces = connection.send(Text("hello"), Unmasked)?
```

`receive` takes whatever arrived and returns the events it completes. `send`
returns pieces to write. The program, or a runner, does the reading and writing.

## Decisions

- **Any split of the input gives the same events.** A head of at most 14 bytes is
  the only thing read again. Text is checked as it arrives, so a message that
  cannot become valid fails at once, and each byte is checked once.
- **The caller replies to a ping, with `reply`.** The pong needs a mask key at a
  client, takes room in the queue of a peer that may not be reading, and must
  stop once the end is closed. All three are the caller's to know. `reply` takes
  any event and returns what the protocol requires, so a runner passes it every
  one.
- **What masks a frame is a type.** Only `Connection(Unmasked)` comes from
  `Connection.server`, and it cannot send a masked frame. At a client each frame
  needs a `MaskKey`, which the program draws from its `Entropy`.
- **A failure is final.** It is the last event, and `reply` returns the `Close`
  that says why. A stream that ends early is a failure too, by `receive_end`.
- **A message has a limit that the caller sets,** tested when a frame's head
  arrives, before its payload is stored.
- **The handshake is headers.** `accept` takes a request's headers and returns the
  response's, so any HTTP library can carry them.
- **A payload to send is not copied by a server.** The pieces are a head and the
  message's own bytes, so sending one message to many clients stores it once.

## Serving

[`server`](server/src/server.fn) is a package of its own, since it needs a target
with sockets and the protocol does not. A program gives it a step from a state and
what happened to the next state and what to do:

```ruby ignore
echo(state, Received(client, message)) -> (state, [Send(client, message)])
echo(state, _) -> (state, [])
```

- **A step returns what to send.** So it is tested without a network, and never
  waits for a client.
- **A slow client is dropped, never waited for.** The program sets how many bytes
  may wait for a client. A client with much waiting is not read from, so one that
  only echoes is slowed down before it is dropped.
- **Its reply to a message is sent before the reply to what came next,** even where
  both came in one read.
- **Reading and writing go on at once,** over two streams of a connection, so a
  message reaches a client that sends nothing.

## Examples

- [`echo.fn`](examples/echo.fn): Send each client what it sends.
- [`chat.fn`](examples/chat.fn): Send what each client says to all the others.

## Limits

No extensions, so no compression. A message is sent as one frame, and received
whole.
