# Tasks

A prototype, on x86-64 Linux. [examples/live](../examples/live/README.md) is a program
that uses most of it, and [http.fn](../examples/tasks/http.fn) a server on every processor.

**What waits takes turns. What computes runs at once.**

Faun already tells the two apart. A function with `!` may wait, so tasks take turns on
one thread, and another goes on only where one waits. A function without `!` cannot wait,
and nothing can observe it, so any processor may compute it. There are no locks, atomics,
futures or handles, and `async` is not a kind of function.

What waits and shares nothing can run on another thread too. `host.workers.run!` means the
same as calling the function here, and differs only in where it runs.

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

# A function with effects on another thread, while the other tasks go on.
host.workers.run!(path, read_all!)

# The same as `each_at_once!`, on every processor.
host.workers.each_at_once!(10000, |_| listener.accept!(), |client| converse!(client))

# One on another thread, and a channel to it.
host.workers.with_worker!(file, write_down!, |journal| journal.send!(line))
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
- **A plain `sleep!` does not say that it was stopped.** It returns early, and the next
  wait that can fail says so. Use `sleep_until!` in a loop that waits for nothing else,
  and before what must not happen early: `clock.sleep_until!(deadline)?`.
- **A change is one step.** `change!` takes a pure function, which cannot wait, so no
  other task sees it half made. Between two changes others may have made theirs.
- **Turns go round.** A task goes on where it need not wait, at most 16 times in a row.
  Then each other task that can go on has a turn before it.
- **At most one task reads a resource, and at most one writes to it.** The checker rejects
  a program where two that run at once may, and one where a task closes what it was lent.
  `Shared` is for any number of tasks. `all!` and `each_at_once!` run the same function
  for each item, and the checker does not know how the items differ. So what only one of
  the tasks reads goes in `both!`.
- **A shared state stays where it is.** The checker rejects a program that returns a
  `Shared`, keeps it in another state or takes it to another thread.
- **Threads share nothing.** What a function on another thread is given, captures and
  returns is copied, so no count is atomic. A resource can be given to it, and not
  captured by it. A stop reaches it as it reaches any task.

## How it works

Three routines have no body, as those of the system have none, and the compiler writes
what they do:

```ruby ignore
# Starts a task: calls the function, and returns when it pauses or is done.
start_task! : (s, s => Step(ask, answer)) => Step(ask, answer)
# Pauses the task that this runs in, and returns what it goes on with. Where no task runs,
# returns its second argument.
pause_task! : (ask, answer) => answer
# Goes on with a paused task, until it pauses again or is done.
resume_task! : (Task(answer), answer) => Step(ask, answer)

Step(ask, answer) : [Done(Bool, Wrapped), Paused(ask, Task(answer))]
```

Everything else is a library in Faun, [tasks.fn](../library/targets/x86_64-linux/tasks.fn):
the combinators, stops, limits, shared states, the timers and the loop over `epoll`. The
compiler knows nothing of them. Tasks of several types are kept in one list, so there is
also `wrap`, which makes a `Wrapped` of any value, and `unwrap`.

A function of the library that waits first asks whether a task runs it. If none does, it
calls the system and blocks, so it needs no other version and its type says nothing about
it:

```ruby ignore
read_some!(TcpStream(socket), count) -> wait_unread!(socket) is (
  Error(Alone) then socket.read!([], count)
  Error(Stopped) then Error(Stopped)
  Ok(_) then receive_in_turn!(socket, count)
)
```

A pass in Barb, [pausing.rs](../src/barb/src/pausing.rs), splits each function that a task
pauses in at each pause. What is left to do becomes a value: a tag for the place, and the
locals that are read later. A paused task is that value and has no stack. Outside of tasks
`pause_task!` is its second argument, so a program without them has none of this in it.

The checker knows which two tasks may not run at once by one rule for names: a routine of
the system called `wait_…!` is how a program waits for the resource it is passed.

What a task waits for, and what it no longer waits for, is noted on the way out and goes
to that loop together, so a wait is one pause however many limits are around it.

`workers.run!` and `workers.each_at_once!` are made of the same parts: a thread, on which
the loop runs until an event tells it to stop, and channels, which wait as sockets do.

Since a paused task is a value, a test can compare two of them. `try_every_order!` answers
for the system, tries every order in which its answers may come, and goes on from each state
once. It prints the steps to one that is wrong, as in
[orders.fn](../examples/tasks/orders.fn). For that there is one more routine without a body,
`key_of`, which makes numbers of a value, also of a task. What would run on another thread
runs in place there, which means the same.

## What to know

- **A long pure call keeps every task waiting** until it is moved with `cores.run!`, and
  so does what blocks, such as a file, until it is moved with `workers.run!`. Nothing
  warns about it.
- **Tasks can wait for each other.** Where no other wait is left that could end it, a wait
  for a change returns `Error(Abandoned)`.
- **A stop can be ignored,** by a task that goes on after `Error(Stopped)`. After a
  thousand more waits in a row the program ends, with a message.
- **A job cannot be stopped.** Its caller waits for it, so cut long work into parts.
- **`Stopped` is in the error types of all that waits,** also where there are no tasks.

## What is missing

- These still block every task: files, standard output and `programs.run!`.
- [http](../examples/libraries/http/README.md)'s and
  [websocket](../examples/libraries/websocket/README.md)'s servers still use the poller. The
  room converses over their protocols, which needed no change.
- On one core an HTTP server as tasks answers fewer requests than one on the poller with 64
  connections, and about as many with 400. The same program uses more cores where it may.
  Requests a second, the middle of three runs, which differ by up to a quarter:

  | Server and connections   | Poller  | Tasks   |
  | ------------------------ | ------- | ------- |
  | One core, 64             | 172,000 | 134,000 |
  | One core, 400            | 132,000 | 137,000 |
  | Two cores, 64            |         | 305,000 |

- A program with tasks is larger and compiles more slowly. The room is 1.0 MB and takes
  about 5 seconds.
- `try_every_order!` does not pretend new connections or writes that are cut short.
- Values are copied about three times on their way between threads. A job could read its
  caller's memory where it lies, as the caller waits for it.
- macOS, Windows and WASI.
