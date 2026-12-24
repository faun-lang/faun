# Tasks

A prototype, on x86-64 Linux. [examples/live](../examples/live/README.md) is a program
that uses all of it.

**What waits takes turns. What computes runs at once.**

Faun already tells the two apart. A function with `!` may wait, so tasks take turns on
one thread, and another goes on only where one waits. A function without `!` cannot wait,
and nothing can observe it, so any processor may compute it. There are no locks, atomics,
futures or handles, and `async` is not a kind of function.

## What a program writes

```ruby ignore
# Runs two tasks and returns both values. The first `Error` stops the other.
both!(|_| fetch!(one), |_| fetch!(two))?

# The same for each item of a list.
all!(addresses, |address| fetch!(address))?

# Runs two tasks until one ends, and stops the other.
first!(|_| host.stop_requests.wait!(), |_| serve!(listener))

# Starts a task for each item that the first function returns, at most 1,000 at once.
each_at_once!(1000, |_| listener.accept!(), |client| converse!(client))

# Stops what is inside after a while, and returns `Error(TimedOut)`.
host.monotonic_clock.within!(Duration.of_seconds(5), |_| client.read_some!(4096))

# Lets what is inside finish though the task was told to stop, for a while.
host.monotonic_clock.finish_within!(Duration.of_seconds(5), |_| client.write!(response))

# A value that tasks share, and what waits for it to change.
with_shared!(Room.empty, |room| (
  room.change!(|room| (room.add(event), {}))
  room.read_when!(|room| room.after(seen))?
))

# A pure function on other processors, while the other tasks go on.
host.cores.run!(tile, render)
host.cores.map!(files, digest)

# A function with effects on a thread of its own, and a channel to it.
(sender, receiver) = host.workers.channel!()?
host.workers.start!((file, receiver), write_down!)
```

What waits is written as it was before: `client.read_some!(4096)` lets the others go on
where there are any, and blocks where there are none. A channel between tasks is a shared
list, and needs [20 lines](../examples/live/queue.fn).

## Rules

- **Nothing outlives the call that started it.** `both!` returns once both have ended. So
  what they used can be closed on the next line, and no task is ever lost.
- **A stop is an error.** A task that is told to stop gets `Error(Stopped)` from what it
  waits for, and from each wait after that. It runs its own code to the end, closes what
  it has, and returns. Nothing is dropped from outside.
- **A change is one step.** `change!` takes a pure function, which cannot wait, so no
  other task sees it half made. Between two changes others may have made theirs.
- **Each wait is a turn.** What waits lets the others go on also where it need not wait,
  and whoever has waited longest is next.
- **At most one task reads a resource, and at most one writes to it.** The checker rejects
  a program where two that run at once may, and one where a task closes what it was lent.
  `Shared` is for any number of tasks. `all!` and `each_at_once!` run the same function
  for each item, and the checker does not know how the items differ. So what only one of
  the tasks reads goes in `both!`.
- **A job reads and returns values.** They are copied to the other thread and back.
  Nothing is shared between threads, so no count is atomic.

## How it works

A pass in Barb, [pausing.rs](../src/barb/src/pausing.rs), splits each function that a task
waits in at each wait. What is left to do becomes a value: a tag for the place, and the
locals that are read later. A paused task is that value and has no stack. The combinators,
the timers and the loop over `epoll` are a library in Faun,
[tasks.fn](../library/targets/x86_64-linux/tasks.fn).

A program without tasks has none of this in it.

Since a paused task is a value, a test can compare two of them. `try_every_order!` answers
for the system, tries every order in which its answers may come, and goes on from each state
once. It prints the steps to one that is wrong, as in
[orders.fn](../examples/tasks/orders.fn).

## What to know

- **A long pure call keeps every task waiting** until it is moved with `cores.run!`.
  Nothing warns about it.
- **Tasks can wait for each other.** Where no other wait is left that could end it, a wait
  for a change returns `Error(Abandoned)`.
- **A stop can be ignored,** by a task that goes on after `Error(Stopped)`. After a
  thousand more waits in a row the program ends, with a message.
- **A job cannot be stopped.** Its caller waits for it, so cut long work into parts.
- **`Stopped` is in the error types of all that waits,** also where there are no tasks.

## What is missing

- These still block every task: files, standard output, UDP and so `dns`, looking up
  names, `programs.run!`, and the sockets of a display or sound server.
- [http](../examples/libraries/http/README.md)'s and
  [websocket](../examples/libraries/websocket/README.md)'s servers still use the poller. The
  room converses over their protocols, which needed no change.
- With 5,000 connections an HTTP server as tasks answered 96,000 requests a second and the
  poller's 143,000. After a request a connection has 10 to 12 KB, and 7 KB with the poller.
  Nothing was tuned.
- `try_every_order!` does not pretend new connections, writes that are cut short, or
  threads.
- Values are copied about three times on their way between threads. A job could read its
  caller's memory where it lies, as the caller waits for it.
- The pass knows the functions it completes by name.
- macOS, Windows and WASI.
