# Tasks

A chat server has to wait for many clients at once. In Faun it runs a task for each
client. The tasks take turns on one thread, and the turn passes to another task when
the current one waits, as in `client.read_some!(4096)`.

A function without `!` cannot wait and has no effects, so a program can also run it on
another processor with `host.cores.run!`. `host.workers.run!` runs a function with effects
on another thread. Both return what a plain call would have returned.

Tasks work on x86-64 Linux and on macOS, and threads work on Linux.
[examples/live](../examples/live/README.md) is a program that uses most of this page, and
[http](../examples/libraries/http/README.md) is a server built with it.

## Using tasks

```ruby ignore
# Runs two tasks and returns both values. The first `Error` stops the other.
both!(|_| fetch!(one), |_| fetch!(two))?

# The same for each item of a list.
all!(addresses, |address| fetch!(address))?

# Runs two tasks until one ends, and stops the other.
first!(|_| host.stop_requests.wait!(), |_| serve!(listener))

# Starts a task for each item that the first function returns, at most 1,000 at once.
each_at_once!(1000, |_| listener.accept!(), |client| converse!(client))

# Stops the function after 5 seconds and returns `Error(TimedOut)`.
host.monotonic_clock.within!(Duration.of_seconds(5), |_| client.read_some!(4096))

# Gives the function 5 more seconds to finish after the task is told to stop.
host.monotonic_clock.finish_within!(Duration.of_seconds(5), |_| client.write!(response))

# Shares a value between tasks, and waits for it to change.
with_shared!(Room.empty, |room| (
  room.change!(|room| (room.add(event), {}))
  room.read_when!(|room| room.after(seen))?
))

# Runs a pure function on another processor while the other tasks continue.
host.cores.run!(tile, render)
host.cores.map!(files, digest)

# Runs a function with effects on another thread while the other tasks continue.
host.workers.run!(path, read_all!)

# The same as `each_at_once!`, on every processor.
host.workers.each_at_once!(10000, |_| listener.accept!(), |client| converse!(client))

# Runs a function on another thread, with a channel to it.
host.workers.with_worker!(file, write_down!, |journal| journal.send!(line))
```

The same `client.read_some!(4096)` blocks the program when it runs outside a task. There
is no channel type for tasks, since a shared list and
[20 lines of code](../examples/live/queue.fn) do the same.

## Rules

`both!` returns once both of its tasks have ended, and the other functions that start
tasks do the same. The caller can close what the tasks used on the next line.

A task that is told to stop gets `Error(Stopped)` from its current wait and from every
wait after that. It then runs its own code to the end, so it can close its files and
connections before it returns.

`change!` takes a pure function, which cannot wait, so other tasks see a shared state
either before the change or after it. Another task may change the state between two calls
of `change!`.

A wait that already has its result returns at once. After 16 of those in a row, the other
tasks that are ready run first.

At most one task may read a resource, and at most one may write to it. The checker rejects
a program that starts two tasks which could break this rule, or a task that closes a
resource it was lent. `all!` and `each_at_once!` run the same function for every item, so
the checker assumes that any two of those tasks use the same resources. If only one task
reads a resource, start that task with `both!`. Any number of tasks can use a `Shared`.

The checker also rejects a program that returns a `Shared` from `with_shared!`, stores it
in another state or passes it to another thread.

Threads have no memory in common. The arguments, captured values and result of a function
on another thread are copied, which lets reference counts stay non-atomic. A resource can
be passed to the function but cannot be captured by it. A function on another thread is
told to stop in the same way as a task.

## Implementation

The compiler provides two routines:

```ruby ignore
# Starts a task. Calls the function, and returns when it asks the loop for something or ends.
start_task! : (s, s => Step(answer)) => Step(answer)
# Answers a paused task, and returns when it asks again or ends.
resume_task! : (Task(answer), answer) => Step(answer)
```

A `Step` is what a task came to: its result, or what it asks with the rest of the task. It
has a constructor for each thing a task can ask. These are some of them:

```ruby ignore
Step(answer) : [
  Done(Bool, Wrapped),
  Until(U64, Task(answer)),
  Readable(U32, Task(answer)),
  Receive(U32, Nat, Task(answer)),
  Send(U32, Sent, Task(answer)),
  TakeState(Nat, Bool, Task(answer)),
  Start(Role, Step(answer), Task(answer)),
]
```

The rest is a Faun library in two files. [tasks.fn](../library/targets/x86_64-linux/tasks.fn)
has the functions above and what each asks. [loop.fn](../library/targets/x86_64-linux/loop.fn)
has the loop that answers, which waits in `epoll` on Linux and in `kqueue` on macOS, and the
timers. They also use `wrap` and `unwrap` from the compiler, to keep tasks of different types
in one list.

A library function that waits is a request. Its type names a constructor of `Step`, and its
body is for calls where no task is running:

```ruby ignore
until! : U64 => Answer where Waits(Until)
until!(time) -> (
  sleeping!(time)
  Fine
)
```

In a task the body does not run. The task pauses with `Until(time, task)`, and `until!`
returns what the loop resumes it with. A request that is passed a handle has its number
in `Step`, since the task keeps the handle. Only a target's package can declare one.

`receive!` is a request for a whole read. The loop reads once there is something to read,
and resumes the task with the bytes. `send!` is one for a write, which the loop tries at
once. Some functions do something else where no task is running. For them, `take_turn!`
fails with `Alone` there, as its body returns `NoTask`:

```ruby ignore
write_some!(OutputPipe(handle), bytes) -> take_turn!({}) is (
  Error(Alone) then outcome(handle.write!(bytes)).map_error(write_error)
  Error(Stopped) then Error(Stopped)
  Ok(_) then write_in_turn!(handle, bytes)
)
```

Starting tasks and using a shared state are requests in the same way. `both!` first asks
with `gather!`. Where that returns `NoTask`, it starts a loop.

The Barb pass [pausing.rs](../src/barb/src/pausing.rs) splits a function at each call that
can pause. The rest of the function becomes a value, with a tag for the place and the
locals that are read afterwards. That value is the paused task, so a task needs no stack
of its own. In a program without tasks, every request is a call of its body. The compiler
leaves out of the loop what answers a request that the program never makes.

Each thread has one loop, which keeps all of its tasks in one table. A task pauses to ask
the loop for something, such as to wait for a socket or to take a shared state. When a task
changes a shared state, the tasks that wait for it join a line, and the loop resumes them
from the table. It asks the system what else is ready once that line is empty, and also
after every 64 tasks from it, so that a socket is served while tasks keep waking each other.
A time limit belongs to the task that set it, so `within!` starts no task.

The checker finds the resources that a task waits for by the system routines that are
declared `where Waits`. Each waits for the resource passed to it.

`workers.run!` starts a thread that runs the same loop, and a channel can be waited for in
the same way as a socket.

A test can compare two paused tasks, since they are values. `try_every_order!` uses this to
run a program in every order in which the system could complete its waits, and prints the
steps that lead to a wrong result. [orders.fn](../examples/tasks/orders.fn) is an example.
It compares states with `key_of`, another compiler routine, which turns any value into
numbers. Functions for other threads run in place during such a test.

## Common problems

- A long pure call blocks every task on its thread, and the compiler does not warn about
  it. Run it with `cores.run!`. Files block too, so use `workers.run!` for slow ones.
- Two tasks can wait for each other. A wait for a change returns `Error(Abandoned)` once
  no other task is left that could make one.
- A task can ignore `Error(Stopped)` and continue. The program ends with a message after a
  thousand more waits in a row.
- A pure function that runs on another processor cannot be stopped, and its caller waits
  until it returns. Split long work into parts.
- Every operation that waits has `Stopped` in its error type, also in programs without
  tasks.

## Limitations

- Files, standard output and `programs.run!` block every task on the thread.
- The [websocket](../examples/libraries/websocket/README.md) server still uses the poller.
- Threads are missing on macOS, so `host.cores` and `host.workers` are too. Windows and
  WASI have neither tasks nor threads.
- A message between threads is copied about three times.
- A program with tasks is larger and compiles more slowly. The chat server is 1.3 MB and
  takes about 7 seconds to compile.
- `try_every_order!` cannot simulate new connections or partial writes.

On one core, the [http](../examples/libraries/http/README.md) server does more work for a
request than the server on the poller that it replaced: 13,600 instructions, where that one
took 12,200 when it was last measured. Part of the difference is the memory allocated and
freed at each pause.
