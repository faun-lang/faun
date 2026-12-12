# Concurrency

An open question, with a direction proposed. Nothing here is built. This
note owns how pieces of one Faun program could run at the same time, or
interrupt one another, on an operating system and on a board with none.
Waiting for many things in one piece is the
[poller](../language/effects/README.md#events)'s, which is built.

## The rule

**Between two pieces of running code, only two things cross: a value, and a
resource passed whole.** A value sent behaves as a copy. A resource
belongs to one piece at a time, as a file belongs to one function.

There is no shared variable, so there are no locks to take and no data races
to have. Each form below is this rule applied to a different pair of pieces.

| Pieces                      | What they are | When one starts         |
| --------------------------- | ------------- | ----------------------- |
| the parts of a parallel map | threads       | a call, which waits     |
| program and pure task       | threads       | the program starts it   |
| worker and worker           | threads       | the program starts it   |
| program and recorder        | one processor | the hardware interrupts |
| program and interrupt step  | one processor | the hardware interrupts |

## The forms

Waiting for many things needs no second thread. One loop with a poller
watches every connection and timer, has the program's state and does its
effects. Work done elsewhere comes back to it as one more event, so every
form feeds that loop and none replaces it. Threads are for the other
problem, which is computing on several cores.

- **A parallel map** applies a pure function to a list's elements on
  several cores. Its result is `map`'s, always, because the call waits for
  every part, so it is not an effect. How many cores it uses is the
  compiler's and the host's to choose.
- **A pure task** runs one pure function while the loop continues, and its
  result is an event.
- **A worker** is another loop, on a thread of its own with a heap of its
  own, for effects or long-lived state that need a core. It takes one
  message at a time and returns its next state. A server with a loop on
  each core is the clearest case: each keeps the connections it accepts, so
  connections stay where they are and pure work moves. This is the actor
  model with few, large actors, about one to a core.
- **A recorder** is the target's code for an interrupt on a board. It notes
  what happened and returns, as a kernel does for a network card, and the
  program hears of it the next time it waits. A full queue is an event of
  its own, never bytes silently lost.
- **An interrupt step** is the program's code, for a reaction that cannot
  wait. The target keeps the step's state and calls the step with it at
  each event, one event at a time, so events share state without a lock. A
  step may interrupt the program halfway through an allocation. So it
  reaches no allocation, its state and events have a fixed size, its stack
  is known, and it waits for nothing. Each of these is a compile error
  where it does not hold.

Many actors on one core are a library over the poller and need none of
this.

## What the compiler has to know

A host routine takes numbers and bytes, so the poller is host routines and
Faun code. Two things are more than that:

- **Run this function elsewhere.** It is named where it is started, so no
  function value is stored, but it is a second place a program is entered,
  and Barb has
  [exactly one](../../crates/barb/README.md#input-program-requirements). A
  thread, a second core and an interrupt step all need this.
- **Send it a value.** A message has any type, so the compiler writes the
  code that copies it or marks it shared, from the layout it already frees
  it by.

Below those, and out of a program's sight, each thread needs its own
allocator and stack. The host supplies the thread, and a way to wake
another thread's poller.

## What a program cannot see

Faun's values have no identity, so a program cannot tell whether a message
was copied or shared. The first version can copy everything. Later ones can
move a value that nothing else has a claim on, lend one to a reader known
to finish first, or mark one shared and count it with the slower
operations two threads need, with no change to a program.

So a small edit can cause a program to copy what it used to share. Faun
already accepts that cost for writing a list in place, and the recourse is
the same: a profile, which has to name the message and the line that sent
it.

**Where a mistake would only slow a program, the compiler decides and the
profiler reports. Where it would make a program wrong, it is a compile
error.** Copying is the first kind. An interrupt step that allocates is the
second.

## What this gives up

- **Many threads updating one structure,** as a database's engine or a
  concurrent hash map does. One worker owns the structure and the others
  send it requests, or it is split among them.
- **A reaction within microseconds, proven.** A step reacts at once, but
  nothing here bounds how long it takes.
- **A worker for each small thing.** A worker is a thread, with its own
  heap.

## Open questions

- **What has to become a resource.** A pin or a serial port must have one
  owner for steps and recorders to be safe. Only a target's routine can
  make a type a resource today.
- **How a worker is stopped,** by the worker that started it. It is a
  resource, so something must finish it.
- **How large an inbox is,** and who says so.
- **What a worker may do.** It starts with the capabilities it is sent.
  Whether two workers may both write to standard output is not settled.
- **Sharing on a processor without atomic counting,** such as the
  Cortex-M0+ of a two-core Pico. It would copy, or take one of the chip's
  locks.
- **Several levels of interrupt,** where one step may interrupt another.
- **What to build first.** An actor library on one core needs nothing new,
  and would show whether actors read well in Faun. A parallel map needs
  threads and an allocator for each, but no inbox.

## Rationale

### Why pure work before workers?

It needs less and covers more. Most programs that want a thread want a
calculation out of the way, and a pure function can be moved without a
program saying anything of messages, state or stopping. What it needs,
threads and an allocator for each, a worker needs too.

### Why a loop on each core, and not one queue of work that threads steal from?

Tokio's threads take turns at one `epoll` and steal ready tasks from one
another, which evens out uneven work. But a task then moves between threads
at any pause, with everything it owns. Faun's threads have separate heaps,
so a connection would be copied or counted slowly each time. The cost is
that one core can be swamped while another is idle, and the recourse is
that pure work does move.

### Why not threads so cheap that each connection has one?

Go and Erlang have them, and "connect, send, read the reply" is then
written straight down, where the poller splits it up. This is the strongest
case against what is here. They need a scheduler in the runtime and a stack
for each, which a board has no room for.

### Why not channels?

An inbox is a channel with one reader. Channels that anyone may read and
write, as Go's are, make it harder to see who owns what, and to see that a
program cannot stop itself.

### Why not transactions on shared variables?

They suit a shared table well, as in Haskell, but they would bring mutable
variables to a language with none.

### Why not shared memory with locks?

Because the language would have to say what two threads may do to one
value, and Faun has no mutable value to say it of. A lock would guard
nothing a program can change. The cost is the first item given up above,
and the recourse is one owner.

### Why not let threads share every value, since none changes?

Because the runtime changes them. A value's count is written whenever
someone keeps it, and an unshared buffer is written in place. Counting
every value so that two threads may do it at once is slow: Lean's programs
took 1.89 times as long by geometric mean
([Counting Immutable Beans](https://arxiv.org/abs/1908.05647)), and Koka's
5% to 59% longer. So only a value that has crossed would be counted that
way.

### Why a bounded inbox?

An unbounded one is the default in Erlang and Pekko, and a receiver that
falls behind then fills the machine's memory. Fred Hebert, writing of years
of Erlang in production, says there are only two choices:
[block on input, or drop data](https://ferd.ca/queues-don-t-fix-overload.html).
A queue that grows puts off the choice. A send that returns the message
where the inbox is full gives the choice to the program. The cost is that
every sender has a case for it.

### Why no call that waits for a reply?

Two workers that call each other would wait for ever. Swift's actors avoid
that by taking other messages while they wait, and an actor's state can
then change in the middle of a function. Gleam's call takes a time limit,
and the caller crashes when it passes. Here the reply is a message, handled
where every message is. The cost is that a question and what follows from
its reply are two pieces of code, as they are with the poller.

### Why not `async`?

It would split every function in two, as [effects](../language/forms/effects.md) says,
and it is a way to wait for many things in one thread, which the poller
does.

### Why not processes?

They need nothing new of the compiler, only a host that starts them and
gives them pipes, and [processes](../language/effects/README.md#processes) keeps them
as the coarse form. An actor library could run over them before there are
threads. A board has none, starting one costs more than a thread, and
nothing can be lent to one.
