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
- **The caller answers a ping, with `reply`.** An answer needs a mask key at a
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

## Limits

No extensions, so no compression. A message is sent as one frame, and received
whole.
