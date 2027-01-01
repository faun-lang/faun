# A pure scheduler

A prototype of [tasks](../../docs/tasks.md) in which a pure function decides what runs next
and a small loop does it. It is a host of its own for x86-64 Linux, with sleeps, turns,
`both!`, `first!`, `within!` and connections on the loopback address.

```sh
cargo build --release -p faun
prototypes/scheduler/run.sh prototypes/scheduler/examples/echo.fn
COMMAND=test prototypes/scheduler/run.sh prototypes/scheduler/examples/model.fn
```

| File                                    | Has                                                        |
| --------------------------------------- | ---------------------------------------------------------- |
| [scheduler.fn](host/scheduler.fn)       | `Event`, `Action` and the usual scheduler, all of it pure  |
| [loop.fn](host/loop.fn)                 | the loop, which has the tasks and makes the system calls   |
| [tasks.fn](host/tasks.fn)               | `both!`, `first!`, `within!`, `sleep!` and `yield!`        |
| [echo.fn](examples/echo.fn)             | a server and two clients, and a read that is stopped       |
| [stopping.fn](examples/stopping.fn)     | tasks that end, fail and are told to stop                  |
| [simulated.fn](examples/simulated.fn)   | a scheduler that runs 63 hours of retries at once          |
| [faulty.fn](examples/faulty.fn)         | what the loop reports when a scheduler forgets a task      |
| [model.fn](examples/model.fn)           | tests of the scheduler with no tasks, clock or loop        |

## The split

```ruby ignore
Scheduler(s) = where s.decide : (s, Event) -> (s, Action)

run_with!(Fifo.new, |_| program!(host))
```

The loop reports one event, such as `Slept(2, 5000)` or `Ended(1, False)`, and the scheduler
returns one action, such as `Resume(3)` or `WaitUntil(9000)`. A scheduler has only the
numbers of tasks, so it cannot copy or drop one. If it continues a task that does not wait,
or finishes while one still does, the program ends with a message that names the task.

Reading the clock is an action too (`Look`). `simulated.fn` therefore needs no other loop: it
wraps the usual scheduler and answers `Look` and `WaitUntil` itself.

`decide` returns one action and keeps what is ready in its own state. A version that returned
a list of actions allocated memory for each event, since the compiler did not join the list
with the loop that reads it, and took 1.8 times the instructions.

## Cost

Instructions in user space, counted by callgrind, as the difference between 11,000 and 1,000
rounds. The loops are not equal: main's also has shared states, threads, signals and tests of
every order.

| One round                                       | This  | Main  |
| ----------------------------------------------- | ----- | ----- |
| Each of two tasks sleeps for a nanosecond       | 1,648 | 1,613 |
| `both!` of two functions that never wait        | 1,716 | 4,067 |
| A byte there and back between two tasks         | 5,166 | 5,606 |
| Each of two tasks takes a turn                  | 732   |       |

A turn and a `both!` allocate nothing. In the first version, without sockets, a turn took 231
instructions, and 151 with a scheduler that only knows two tasks. About 13 of those 151 made
and tested the tags of `Event` and `Action`, which are in registers. The compiler could turn
these into jumps, but does not yet.

## What the compiler needed

With sockets in the loop, each step copied the whole table of tasks: a turn among 1,024 tasks
took 215,597 instructions. `normalize` had changed a second write to one place of a list so
that it went to the list before the first write, which another path still needed. The pass
[rewritten.rs](../../src/barb/src/rewritten.rs) undoes that where both are needed, and the
turn takes 395.

## Open

- The loop got slower as it grew: a turn went from 231 instructions to 366 with sockets, as
  the compiler no longer joins all of it into one function.
- There are no shared states, threads, `all!` or `each_at_once!`. A shared state needs events
  for a change and for a task that waits for one.
- A scheduler can let a task wait for ever beside others that go on. The loop only notices
  once the scheduler finishes.
- `both!` runs each function up to its first wait before the scheduler hears of it.
- `both!` needs `run_with!` around it, and ends the program without.
