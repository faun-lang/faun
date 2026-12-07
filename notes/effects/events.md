# Events: the reactor, with completion-shaped custody

**Status: the linear poller is built, as an ordinary library.** The
[`poller`](../../crates/frontend/examples/libraries/poller/README.md) has
`Accept`, `Receive` and `Send`, each with a deadline, `After` and
`Interrupt`, completion-shaped as proposed here. The host, on x86-64 Linux
and Apple Silicon macOS, has only a `Watcher`, which is told of sockets and
reports which are ready, over `epoll` or `kqueue`. A socket it watches never
waits, and returns `WouldWait` where it would. A program's loop is one
function that calls itself last, which runs in constant stack. The entry
profile (`init!`, `handle!`, `finish!`) is not built, and the rest of this
note is a brainstorm that builds on Ori's `design/reactor.md`.

Networking, audio and graphics all need a program that outlives one `main!`
activation and waits on several things at once. Faun has no async, no
threads and no effectful callbacks, so the loop lives in the host and calls
total Faun handlers.

## Ori's contract

```faun
init! : Host => Outcome
handle! : (Host, State, Event) => Outcome
finish! : (Host, State) => []

Outcome : [Continue(State, List(Source)), Stop(State), Fail(Str)]
```

Waiting resources live in the reactor's custody, each with a payload the
program chose. An event returns the resource and its payload to one
activation. The activation does bounded work and returns the resource to
custody, closes it, or keeps it in `State`. Custody is one-shot. When
custody is empty, `finish!` runs. The payload is a defunctionalized
continuation: what an async compiler would hide in a generated state
machine, Faun keeps as a named value.

## Sources are operations, not interests

Ori's strawman registers _readiness_: `Tcp(stream, Read, conn)` fires when
the stream is readable, and the handler then calls `read!`. That is epoll's
model. Here each source is an **operation the host performs**, and each
event is its **completion**:

```faun
Source : [
  Accept(TcpListener, c),
  Receive(TcpStream, Nat, c),             # up to n bytes
  Send(TcpStream, List(U8), c),           # some of these bytes
  Read(Reader, Nat, c),                   # stdin, pipes, files
  Wait(Child, c),
  After(Duration, c),
  ...
]

Event : [
  Accepted(TcpListener, Result(TcpStream, AcceptError), c),
  Received(TcpStream, Result([Data(List(U8)), End], ReceiveError), c),
  Sent(TcpStream, Result(Nat, SendError), c),
  Timer(c),
  ...
]
```

### Why completions?

- **Both kinds of OS primitive implement them natively.** A readiness
  backend (epoll, kqueue, `poll`) waits until the stream is ready and then
  makes the syscall. A completion backend (io_uring, IOCP) submits the
  operation and waits for it to finish. Readiness can emulate completion
  for the price of one syscall. Completion can emulate readiness only with
  tricks: the `polling` crate's IOCP backend uses undocumented AFD polling.
  A completion-shaped contract lets every target use its best primitive.
- **WASI 0.3 and the browser fit directly.** Each custody entry becomes a
  pending `future`, a `stream` read or a promise, and the reactor's wait is
  a wait on all of them.
- **Faun avoids the buffer-ownership problem of Rust's io_uring.** An
  operation in flight owns its buffer. In Rust, dropping the future while
  the kernel still writes into the buffer is the well-known cancellation
  hazard. In Faun the buffer and the resource are both in custody, and a
  program cannot touch either until the event returns them. Linearity
  already says so.
- **Handlers get simpler.** The data arrives in the event, so a handler
  does not read after a readiness report and handle `WouldBlock`.
- **Backpressure stays explicit.** `Send` returns how much went, and the
  handler queues the rest again from its payload.

### What does it cost?

One resource cannot have a read and a write outstanding at the same time,
since custody stores each resource once. A full-duplex connection needs
either a `SendReceive(stream, bytes, n, c)` source that completes with
whichever finishes first, or a split of a TCP stream into separately owned
halves, `TcpStream.split : TcpStream -> (TcpReader, TcpWriter)`. **Lean:
split halves.** It is simpler, and matches `shutdown` semantics.

## A linear poller underneath

Custody does not have to exist only inside the reactor entry profile. It is
a linear resource that any `!` code can use:

```faun
Poller.open! : Host => Result(Poller, [Other(Nat)])
Poller.add! : (Poller, Source) => {}              # takes the source's resource
Poller.wait! : Poller => [Fired(Event), Empty]    # returns one
Poller.close! : Poller => Result({}, [NotEmpty])  # only when custody is empty
```

- **Batch programs can multiplex.** A `main!` that downloads ten URLs at
  once adds ten `Receive` sources and calls `wait!` in a loop bounded by the
  number of events it expects. No entry profile is needed, and the loop is
  ordinary total Faun.
- **The reactor becomes the host calling `wait!` forever.** That is the one
  thing a Faun loop cannot do. `init!`, `handle!` and `finish!` stay the
  long-running profile, and the shell's loop is the same poller.
- **Linearity is what makes exposing epoll safe.** A source's resource moves
  into the poller on `add!` and comes back in an event, so a program cannot
  read a stream while the host has a receive outstanding on it. `close!`
  returns `NotEmpty` while custody stores anything, so no resource is
  dropped with the poller.

Ori's reactor note named explicitly owned pollables as the missing piece for
a self-hosted reactor. This is that piece.

### Why is the built poller a library over a `Watcher`?

A target keeps only what creates, stores or closes a handle
([host effects](../host-effects.md#a-targets-package)). Custody, deadlines
and the choice of what to do next are values and a pure step, so they are
Faun code that any program could write differently. The host's part is the
readiness report alone.

### Why is each socket watched once, for both directions?

The watcher reports a change once, as it happens (`EPOLLET` on Linux,
`EV_CLEAR` on both of kqueue's filters on macOS). The poller performs an
operation at once where its socket was last reported ready. It waits only
after the operation would wait, or after a read or a write moved less than
was asked. A request to a server then costs one read and one write, and no
call to change what the kernel waits for.

### Why are operation deadlines not kept in order?

An operation's deadline is stored with the operation. Once the soonest
deadline passes, the poller looks at every operation once and returns those
past theirs. Adding and finishing an operation then costs nothing more,
and most operations finish before their deadline. Timers are rarer and
should fire on time, so they are kept in deadline order.

### Why is `Signals` a capability of its own?

`Interrupt(host.signals, c)` returns `Interrupted` once Ctrl-C or whatever
runs the program asks it to stop, where otherwise the program is stopped at
once. Keeping a program from stopping is authority over it, so a library
needs `Signals` to do it. Like every source it is waited on once: after it
fires, a second Ctrl-C during shutdown stops the program at once.

## Ergonomics: libraries on top

The cost of the reactor is inverted control flow. "Connect, send, read the
reply, parse it" is a state machine written by hand, since there are no
async functions and no stored closures. Three layers keep most programs away
from that:

1. **Blocking calls for batch work.** Most tools never multiplex, and the
   blocking API is the default.
2. **Protocol libraries as pure step functions**, the "sans-I/O" style of
   Python's `h11` or Rust's `quinn-proto`. An HTTP library is
   `step : (Conn, Event) -> (Conn, List(Action))`, with no effects. That is
   Faun's natural style, and it is testable without a network.
3. **Runners.** A library supplies the event handling and takes the app's
   pure function, which second-class functions allow:

   ```faun
   handle!(host, state, event) -> http.serve!(host, state, event, respond)
   respond : (App, Request) -> (App, Response)
   ```

   A server author writes `respond` and never sees an event.

## Timers

`After(duration, c)` uses the monotonic clock and is one-shot, as custody
always is. A periodic timer arms itself again in the handler, which keeps
drift visible: it schedules relative to the intended time, not to when the
handler ran.

## Blocking calls inside a handler

A handler may still call blocking operations, such as `write!` to stdout or
a quick file read. They stall every other source for as long as they take.
That is allowed and documented, as Node's `fs.readFileSync` is. A target
could warn about blocking calls on the handler's call graph (`requirement
report: handle! reaches Reader.read!`).

## Cost model

- One event is one activation. Arena reset and promotion happen per
  activation, and only the entry that fired and the state that was returned
  pay promotion (Ori's "custody is the old generation").
- The host's overhead per source is one custody record: the resource, the
  operation and the payload. There is no task struct, no waker and no stack.
- The reactor loop sits below the checker, because it stores resources
  between activations.
- **Batch programs do not pay.** `main!` does not change. A program that
  never names a reactor entry never links the loop. The poller is an opt-in
  resource, and the reactor an opt-in entry profile.

## Open questions

- Do `Source` and `Event` belong to the host module and grow with each
  contract (`AudioWanted` exists only where audio does), or does each
  contract contribute its own variants? Structural tag rows suggest the
  second: a program's `Source` row is the union of what it uses, and the
  target checks each tag against what it supports.
- Cancellation. With one-shot custody, cancelling is never arming again,
  except for a long operation already in flight, such as a `Receive` on an
  idle connection. A `Cancel` source that returns the resource with a
  `Cancelled` event covers it without a new concept.
- Priority and fairness: unspecified but starvation-free, as in Ori.
- The memory design for state that survives activations.
