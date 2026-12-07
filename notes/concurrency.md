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
| program and recorder        | one processor | the hardware interrupts |
| program and interrupt step  | one processor | the hardware interrupts |
| worker and worker           | threads       | the program starts it   |
| the parts of a parallel map | threads       | a call, which waits     |

## Workers

A worker has its own heap, its own state and an inbox. It takes one message
at a time and returns its next state:

```ruby ignore
resize! : (State, Job) -> State

main!(host) -> (
  worker = host.start!(resize!, first_state)
  worker.send!(Job(image))
  ...
)
```

This is the actor model with few, large actors: about one to a core, where
Erlang has one to a connection. Many small things at once, such as a server's
connections, stay in one worker's [poller](effects/events.md). A message from
a worker is one more source to wait for, beside a socket and a timer.

`resize!` is named where `start!` is called, so no function value is stored.

| Target   | A worker is                  | What it needs                  |
| -------- | ---------------------------- | ------------------------------ |
| Linux    | a thread                     | `clone` and `futex`, no libc   |
| macOS    | a thread                     | calls into libSystem           |
| Windows  | a thread                     | a Windows target               |
| browser  | a Web Worker                 | a browser target               |
| two-core | the other core, as on a Pico | a target for it, and its queue |

Each needs an allocator whose state is the worker's. Today that state is in
the program's globals.

## A parallel map

Workers suit things that happen independently. To make one calculation faster,
a pure function can be applied to a list's elements on several cores:

```ruby ignore
thumbnails = images.parallel_map(shrink)
```

The answer is `map`'s, always, because `shrink` is pure and the call waits for
every part. It is not an effect. How many cores it uses, and how many elements
go to each at a time, are the compiler's and the host's to choose.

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
step! : (Motor, State, Event) -> State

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
- **Copy only what is kept,** where the other side keeps a part.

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
- **More than one entry.** Barb has
  [exactly one](../crates/barb/README.md#input-program-requirements), and a
  worker or a step is another.
- **A full inbox.** `send!` could wait, or answer that it is full. Two workers
  that each wait for the other would never go on.
- **How a worker ends,** and what its owner hears when it runs out of memory or
  stack. A worker is a resource, so something must finish it.
- **What a worker may do.** It starts with the capabilities it is sent. Whether
  two workers may both write to `stdout` is not settled.
- **Freeing a value lent to a worker that runs on its own.** The sender has to
  hear that it is done with. Until then such a value is copied.
- **Several levels of interrupt,** where one step may interrupt another.

## What to build first

1. **The serial recorder,** on the Arduino MKR WiFi 1010. With pins 13 and 14
   joined, the board sends to itself while the program calculates, and a lost
   byte shows.
2. **Pins and ports as resources.**
3. **A parallel map** on Linux, which needs threads and an allocator for each
   but no inbox, and whose answer is checked against `map`'s.
4. **Workers,** then `react!` when a program needs one.

## Rationale

### Why not shared memory with locks?

Because the language would have to say what two threads may do to one value,
and Faun has no mutable value to say it of. A lock would guard nothing a
program can change. The cost is the first item given up above, and the recourse
is one owner.

### Why not let threads share every value, since none changes?

Because the runtime changes them. A value's count is written whenever someone
keeps it, and a buffer held once is written in place. Counting so that two
threads may do it at once is slower on every count, in every program, for the
sake of the few that share.

### Why not `async`?

It would split every function in two, as [effects](forms/effects.md) says, and
it is a way to wait for many things in one thread, which the poller does.

### Why not processes?

They work with nothing new in the language, and
[processes](effects/processes.md#parallelism) keeps them as the coarse form.
A board has none, starting one costs more than a thread, and nothing can be
lent to one.
