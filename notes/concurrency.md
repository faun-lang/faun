# Concurrency

An open question, with a direction proposed. Nothing here is built unless it
says so. This note owns how pieces of one Faun program could run at the same
time, or interrupt one another, on an operating system and on a board with
none. Waiting for many things in one piece is [events](effects/events.md)'s.

## The rule

**Between two pieces of running code, only two things cross: a value, and a
resource handed over whole.** A value sent behaves as a copy. A resource
belongs to one piece at a time, as a `File` belongs to one function.

There is no shared variable, so there are no locks to take and no data races
to have. Everything below is this rule applied to a different pair of pieces.

| Pieces                      | What they are | When one starts         |
| --------------------------- | ------------- | ----------------------- |
| the parts of a parallel map | threads       | a call, which waits     |
| program and pure task       | threads       | the program starts it   |
| worker and worker           | threads       | the program starts it   |
| program and recorder        | one processor | the hardware interrupts |
| program and interrupt step  | one processor | the hardware interrupts |

## The loop in the middle

Waiting for many things needs no second thread. One loop with a
[poller](effects/events.md) watches every connection and timer, and is built
on Linux and macOS. It has the program's state and does its effects. Work done
elsewhere comes back to it as one more event, so everything below feeds that
loop and nothing replaces it.

Threads are for the other problem, which is computing on several cores.

## Pure work on other cores

A pure function gives the same answer wherever it runs, so this is the form
that asks least of a program. It has no inbox, no state and nothing to stop.

**A parallel map** applies a function to a list's elements on several cores:

```ruby ignore
thumbnails = images.parallel_map(shrink)
```

The answer is `map`'s, always, because the call waits for every part. It is not
an effect. How many cores it uses, and how many elements go to each at a time,
are the compiler's and the host's to choose.

**A pure task** runs one function while the loop goes on, and its answer is an
event:

```ruby ignore
poller.add!(Compute(shrink, image, Shrunk))
```

Tasks wait in one queue that any idle core takes from.

Neither helps with input and output, which the poller does, nor with a call
that blocks, such as a read of a file that `epoll` cannot wait for. `io_uring`
can, and the poller's contract already suits it.

## Workers

A worker is another loop, on a thread of its own with a heap of its own, for
effects or long-lived state that need a core. A server with a loop on each core
is the clearest case. Each listens on the same port and keeps the connections
it accepts, so **connections stay where they are and pure work moves.**

It takes one message at a time and returns its next state:

```ruby ignore
serve! : (State, Message) => State

main!(host) -> (
  worker = host.start!(serve!, first_state)
  worker.send!(Reload)
  ...
)
```

This is the actor model with few, large actors: about one to a core, where
Erlang has one to a connection.

- **The inbox is bounded.** `send!` never waits. Where the inbox is full it
  answers `Full` and gives the message back. A program that wants to wait for
  room adds that to its poller, beside everything else it waits for, so two
  workers sending to each other do not stop each other.
- **Messages are taken in order.** Two from one sender arrive in the order they
  were sent. Nothing is said of two senders.
- **A reply is a message.** There is no call that sends and waits for the
  answer.
- **A worker that ends is an event** to the worker that started it, with why:
  it finished, ran out of memory or ran out of stack.

Actors as such are a library. Many on one core need only the poller: a map of
their states, a queue of messages, and one type that lists their kinds, since a
function cannot be stored. They take turns, so a slow one holds up the rest.

## What the compiler has to know

A host routine takes numbers and bytes, so the poller is host routines and Faun
code. Two things are more than that:

- **Run this function elsewhere.** It is named where it is started, so no
  function value is stored, but it is a second place a program is entered, and
  Barb has [exactly one](../crates/barb/README.md#input-program-requirements).
  A thread, a second core and an interrupt step all need this.
- **Send it a value.** A message has any type, so the compiler writes the code
  that copies it or marks it shared, from the layout it already frees it by.

Below those, and out of a program's sight, each thread needs its own allocator
and stack. The allocator's state is in the program's globals today. The host
supplies the thread, and a way to wake another thread's poller.

| Target   | A thread is                  | What it needs                  |
| -------- | ---------------------------- | ------------------------------ |
| Linux    | a thread                     | `clone` and `futex`, no libc   |
| macOS    | a thread                     | calls into libSystem           |
| Windows  | a thread                     | a Windows target               |
| browser  | a Web Worker                 | a browser target               |
| two-core | the other core, as on a Pico | a target for it, and its queue |

Request and reply, time limits, restarting what failed and a loop for each core
are libraries over the two.

## Interrupts

On a board with no operating system, an interrupt stops the program wherever
it is, runs other code, and lets it go on. That other code can come from two
places.

**A recorder** is the target's. It notes what happened and returns, as a
kernel does for a network card, and the program hears of it at its next
`wait!`. A few kinds cover most devices: a flag, a counter, and a queue of
bytes. A host module would say which interrupt uses which, and which registers
to read and clear, as data. A full queue is an event of its own, never bytes
silently lost.

**A step** is the program's, for a reaction that cannot wait:

```ruby ignore
step! : (Motor, State, Event) => State

control = host.react!([Every(1, Tick), Changed(button, Stop)], motor, start, step!)
```

The target keeps the state in memory of its own. At each event it calls
`step!` with that state and stores what comes back, so the interrupt makes the
next call, where a loop would make it itself. One `step!` takes every event
it is given, one at a time, so they share state without a lock.

The program reads a copy of the state with `control.latest!()` and sends an
event with `control.send!(event)`. `motor` is handed over, so the program no
longer has it.

A step may interrupt the program halfway through an allocation. So:

- it reaches no allocation, and its state and events have a fixed size;
- its stack is known, and added to what the program keeps;
- it waits for nothing, and at first it has no recursion.

Each of these is a compile error where it does not hold.

## What a program cannot see

Faun's values have no identity, so a program cannot tell whether a message was
copied or shared. The first version can copy everything, and later ones can do
less with no change to a program:

- **Hand it over,** where nothing else holds the value.
- **Lend it,** where the other side only reads it and is known to finish
  first, as the parts of a parallel map are. A
  [borrowed](machine/memory.md#where-counts-are-placed) parameter touches no
  count, which is what makes reading from two threads safe, and the lender's
  own claim keeps it from being written in place meanwhile.
- **Share it,** where both sides keep it. Koka and Lean mark a value, and all
  it holds, as shared when it goes to another thread, and count only marked
  values with the slower operations two threads need. Koka's mark is a
  negative count, so one comparison finds it along with the other rare cases.
  Faun's inline count already leaves its rare cases, such as a value in the
  image, to a routine, and a mark could be one more. The mark costs a walk of
  the value, once.

So a small edit can make a program copy what it used to share. That is the
bargain Faun already makes for writing a list in place, and the answer is the
same: a profile, which has to name the message and the line that sent it.

**Where a mistake would make a program slow, the compiler decides and the
profiler tells. Where it would make a program wrong, it is a compile error.**
Copying is the first kind. An interrupt step that allocates is the second.

## What this gives up

- **Many threads updating one structure,** as a database's engine or a
  concurrent hash map does. One worker owns the structure and the others ask
  it, or it is split among them.
- **A reaction within microseconds, proven.** A step reacts at once, but
  nothing here bounds how long it takes.
- **A worker for each small thing.** A worker is a thread, with its own heap.

## Open questions

- **What has to become a resource.** A pin or a serial port must have one
  owner for `react!` and recorders to be safe. Only a target's routine can
  make a type a resource today.
- **How a worker is stopped,** by the worker that started it. It is a
  resource, so something must finish it.
- **How large an inbox is,** and who says so.
- **What a worker may do.** It starts with the capabilities it is sent. Whether
  two workers may both write to `stdout` is not settled.
- **Sharing on a processor without atomic counting,** such as the Cortex-M0+
  of a two-core Pico. It would copy, or take one of the chip's locks.
- **Several levels of interrupt,** where one step may interrupt another.

## What to build first

On an operating system:

1. **An actor library on one core,** over the poller there is, to learn whether
   actors read well in Faun and what they ask of a host. It needs nothing new.
2. **A parallel map** on Linux, which needs threads and an allocator for each,
   but no inbox. Its answer is checked against `map`'s.
3. **Pure tasks,** which add a way to wake the poller.
4. **Workers,** when a program needs effects on several cores.

On a board, separately:

1. **The serial recorder,** on the Arduino MKR WiFi 1010. With pins 13 and 14
   joined, the board sends to itself while the program calculates, and a lost
   byte shows.
2. **Pins and ports as resources.**
3. **`react!`,** when a program needs one.

## Rationale

### Why pure work before workers?

It asks less and covers more. Most programs that want a thread want a
calculation out of the way, and a pure function can be moved without a program
saying anything of messages, state or stopping. What it needs, threads and an
allocator for each, a worker needs too.

### Why a loop on each core, and not one queue of work that threads steal from?

Tokio's threads take turns at one `epoll` and steal ready tasks from one
another, which evens out uneven work. But a task then moves between threads at
any pause, with all it holds. Faun's threads have separate heaps, so a
connection would be copied or counted slowly each time. The cost is that one
core can be swamped while another is idle, and the recourse is that pure work
does move.

### Why not threads so cheap that each connection has one?

Go and Erlang have them, and "connect, send, read the reply" is then written
straight down, where the poller splits it up. This is the strongest case against
what is here. They need a scheduler in the runtime and a stack for each, which
a board has no room for.

### Why not channels?

An inbox is a channel with one reader. Channels that anyone may read and write,
as Go's are, make it harder to see who owns what, and to see that a program
cannot stop itself.

### Why not transactions on shared variables?

They suit a shared table well, as in Haskell, but they would bring mutable
variables to a language with none.

### Why not shared memory with locks?

Because the language would have to say what two threads may do to one value,
and Faun has no mutable value to say it of. A lock would guard nothing a
program can change. The cost is the first item given up above, and the recourse
is one owner.

### Why not let threads share every value, since none changes?

Because the runtime changes them. A value's count is written whenever someone
keeps it, and a buffer held once is written in place. Counting every value so
that two threads may do it at once is slow: Lean's programs took 1.89 times as
long by geometric mean, and Koka's 5% to 59% longer. So only a value that has
crossed would be counted that way.

### Why a bounded inbox?

An unbounded one is the default in Erlang and Pekko, and a receiver that falls
behind then fills the machine's memory. Fred Hebert, writing of years of
Erlang in production, says there are only two answers: block on input, or drop
data. A queue that grows puts off the choice. `Full` gives the choice to the
program. The cost is that every sender has a case for it.

### Why no call that waits for a reply?

Two workers that call each other would wait for ever. Swift's actors avoid that
by taking other messages while they wait, and an actor's state can then change
in the middle of a function. Gleam's call takes a time limit, and the caller
crashes when it passes. Here the reply is handled where every message is. The
cost is that a question and what follows from its answer are two pieces of
code, as they are with the poller.

### Why not `async`?

It would split every function in two, as [effects](forms/effects.md) says, and
it is a way to wait for many things in one thread, which the poller does.

### Why not processes?

They need nothing new of the compiler, only a host that starts them and gives
them pipes, and [processes](effects/processes.md#parallelism) keeps them as the
coarse form. An actor library could run over them before there are threads.
A board has none, starting one costs more than a thread, and nothing can be
lent to one.

## What others do

| Language   | What crosses                    | A full inbox         |
| ---------- | ------------------------------- | -------------------- |
| Erlang     | a copy, but for large binaries  | grows                |
| Gleam      | as Erlang, with a typed inbox   | grows                |
| Pony       | the object itself               | senders are paused   |
| Dart       | a copy, or a final answer whole | not said             |
| Swift      | a value nothing else reaches    | does not apply       |
| Lean, Koka | the value, marked as shared     | does not apply       |
| RTIC       | a copy, in a fixed queue        | waits, or is refused |

- **Erlang** shares two things without copying: large binaries, and constants.
  Both exceptions are for large data that is only read.
- **Gleam** is the nearest in shape: an actor is a function of a state and a
  message, and one type lists every message it takes.
- **Pony** shares without copying and proves it by six kinds of reference that a
  programmer writes. Most of them say who may change a value, which Faun's
  values need nobody to say.
- **Swift** proves that a value can be handed over by following what reaches
  what, with no annotation in the common case.
- **RTIC** is the nearest to `react!`. A handler owns its own state, every
  handler runs on one stack, and priorities fixed when the program is built
  make sharing between levels free of deadlock. It does not bound how long a
  handler runs.

Sources:
[Erlang processes](https://www.erlang.org/doc/system/eff_guide_processes.html),
[handling overload](https://ferd.ca/handling-overload.html) and
[queues](https://ferd.ca/queues-don-t-fix-overload.html) by Fred Hebert,
[Gleam actors](https://gleam-otp.hexdocs.pm/gleam/otp/actor.html),
[Pony's backpressure](https://tutorial.ponylang.io/runtime-basics/backpressure),
[Pekko mailboxes](https://pekko.apache.org/docs/pekko/current/typed/mailboxes.html),
[Dart isolates](https://dart.dev/language/isolates),
Swift's [actors](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0306-actors.md)
and [regions](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0414-region-based-isolation.md),
[Counting Immutable Beans](https://arxiv.org/abs/1908.05647) for Lean,
[Perceus](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/)
for Koka, and [RTIC](https://rtic.rs/2/book/en/).
