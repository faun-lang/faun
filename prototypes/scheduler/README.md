# A pure scheduler

A prototype of [tasks](../../docs/tasks.md) in which a pure function decides what runs next
and a small loop does it. It is a host of its own for x86-64 Linux, with sleeps, turns,
`both!`, `first!`, `within!`, `each_at_once!`, shared states, connections on the loopback
address and a wait for any descriptor.

```sh
cargo build --release -p faun
prototypes/scheduler/run.sh prototypes/scheduler/examples/echo.fn
COMMAND=test prototypes/scheduler/run.sh prototypes/scheduler/examples/model.fn
```

| File                                    | Has                                                        |
| --------------------------------------- | ---------------------------------------------------------- |
| [scheduler.fn](host/scheduler.fn)       | `Event`, `Action` and the usual scheduler, all of it pure  |
| [loop.fn](host/loop.fn)                 | the loop, which has the tasks and makes the system calls   |
| [tasks.fn](host/tasks.fn)               | `both!`, `each_at_once!`, `within!`, `sleep!` and others   |
| [shared.fn](host/shared.fn)             | states that tasks share                                    |
| [descriptors.fn](host/descriptors.fn)   | a wait until a descriptor is ready, and starting a program |
| [echo.fn](examples/echo.fn)             | a server and two clients, and a read that is stopped       |
| [stopping.fn](examples/stopping.fn)     | tasks that end, fail and are told to stop                  |
| [simulated.fn](examples/simulated.fn)   | a scheduler that runs 63 hours of retries at once          |
| [faulty.fn](examples/faulty.fn)         | what the loop reports when a scheduler forgets a task      |
| [shared.fn](examples/shared.fn)         | a queue between tasks, and a wait that nobody can end      |
| [channels.fn](examples/channels.fn)     | a channel and a lock, as a library on a shared state       |
| [child.fn](examples/child.fn)           | a wait for a program, as a library on a descriptor         |
| [children.fn](examples/children.fn)     | two programs at once, and one that is stopped              |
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

A shared state is in the loop too. The scheduler hears only its number: `Changed(1, 0)`, or
`Watched(2, 0)` for a task that waits for a change. Once every task that is left waits for
one, the scheduler returns `Abandon`, and that wait returns `Error(Abandoned)`.

## Waits of a library

A program cannot make a new kind of request. It writes a function that waits from those that
there are, and two of them are general:

- `change_when!` waits for other tasks. `channels.fn` makes a bounded channel that can be
  closed, and a lock. Each change wakes every task that waits for the state, so a lock that
  800 tasks want takes 171,000 instructions each time, and 30,000 with 50 tasks.
- `Descriptor.until_readable!` and `until_writable!` wait for the system. `child.fn` waits for
  a program with the first, and the loop knows nothing of programs. Any descriptor that `poll`
  takes will do. Only one task at a time can wait to read each, and one to write.

The scheduler did not change for the second. It hears `Called` and `Blocked`, as for a read.

## Cost

Instructions in user space, counted by callgrind, as the difference between 11,000 and 1,000
rounds. The loops are not equal: main's also has threads, signals and tests of every order.

| One round                                       | This  | Main  |
| ----------------------------------------------- | ----- | ----- |
| Each of two tasks sleeps for a nanosecond       | 1,875 | 1,575 |
| `both!` of two functions that never wait        | 1,920 | 4,067 |
| A byte there and back between two tasks         | 4,561 | 5,380 |
| Each of two tasks waits for the other's change  | 2,681 | 3,167 |
| Each of two tasks takes a turn                  | 880   |       |

The loop gets slower as it grows, but less than it did. Each row is a version of it, and the
numbers are before and after the change to the compiler that is below.

| The loop has                | A byte there and back | A turn of each |
| --------------------------- | --------------------- | -------------- |
| Sockets                     | 5,166, now 4,075      | 732, now 740   |
| and shared states           | 5,582, now 4,351      | 772, now 799   |
| and `each_at_once!`         | 5,918, now 4,541      | 926, now 884   |
| and waits for a descriptor  | 5,874, now 4,561     | 904, now 880   |

What is left is that a larger loop has more state to keep on the stack, and more kinds of
requests to tell apart.

## An echo server beside C, Rust and Go

[bench](bench) has one server five times: epoll by hand in C, tokio on one thread in Rust, a
goroutine for each connection in Go with `GOMAXPROCS=1`, and a task for each connection on
this host and on main's. The server has one core, and two threads on two other cores send 64
bytes on each connection and wait for them to return. This is the median of 11 runs of a
second, 5 for one connection, on a virtual machine with four cores at 2.1 GHz.

| Round trips in a second | 1      | 100     | 1,000   |
| ----------------------- | ------ | ------- | ------- |
| C                       | 22,700 | 134,500 | 84,200  |
| Rust                    | 22,700 | 165,500 | 101,600 |
| Go                      | 17,700 | 111,300 | 73,900  |
| Main                    | 22,600 | 146,500 | 114,000 |
| This                    | 22,900 | 152,100 | 127,000 |

Runs of one server differ by a third and more, and so do sessions: in an earlier one, C was
first at 100 connections with 173,600. Only Go's last place was the same in both. All five
make about one read and one write for a round trip, and 87 to 98% of their time is in the
system. The servers' own work is what differs:

|                                       | C     | Rust  | Go    | Main  | This  |
| ------------------------------------- | ----- | ----- | ----- | ----- | ----- |
| Instructions in user space, each trip | 72    | 780   |       | 2,260 | 1,550 |
| Time in user space, 1,000 connections | 3.9%  | 7.0%  | 12.9% | 5.7%  | 6.3%  |
| 99th percentile, 1,000 connections    | 13 ms | 11 ms | 15 ms | 10 ms | 9 ms  |
| Memory for each idle connection       | 4,130 | 4,865 | 7,826 | 478   | 217   |

The scheduler asks the system what else is ready after 256 turns. It was 64, which is about
20 connections, and then the 99th percentile was 19 ms.

Memory is in bytes, over 5,000 connections, without the system's own. C, Rust and Go keep a
buffer of 4,096 bytes for each connection, as such servers usually do. A Faun task has none
while it waits, since `read!` makes the list once there is something to read. The others can
do so as well, with more code.

```sh
cd prototypes/scheduler/bench
gcc -O2 echo.c -o /tmp/c && gcc -O2 -pthread load.c -o /tmp/load && go build -o /tmp/go echo.go
cargo build --release --manifest-path rust/Cargo.toml --target-dir /tmp/rust
COMMAND=build ../run.sh echo.fn -o /tmp/this
../../../target/release/faun build echo_main.fn -o /tmp/main
python3 run.py 5 100 /tmp/load /tmp/c /tmp/go /tmp/rust/release/echo /tmp/this /tmp/main
```

## What the compiler needed

With sockets in the loop, each step copied the whole table of tasks: a turn among 1,024 tasks
took 215,597 instructions. `normalize` had changed a second write to one place of a list so
that it went to the list before the first write, which another path still needed. The pass
[rewritten.rs](../../src/barb/src/rewritten.rs) undoes that where both are needed, and the
turn takes 395.

With more requests, the loop became three functions that end by calling each other. Each of 16
calls in a round trip passed about 25 values on the stack, a third of all instructions.
`written_beside` in [loops.rs](../../src/machine/src/ir/lower/loops.rs) makes two such
functions one, and [inline.rs](../../src/barb/src/inline.rs) now moves a helper that has come
to have one call. Main's loop gains too: its round trip took 5,606.

## Open

- There are no threads or `all!`, and a task stays on one core.
- A task that computes for long holds up the others.
- To stop a task that started others looks through all tasks.
- A change of a shared state wakes every task that waits for it. A lock needs to wake one.
- A read of a file, or any call that `poll` cannot wait for, holds up every task.
- A scheduler can let a task wait for ever beside others that go on. The loop only notices
  once the scheduler finishes.
- `both!` runs each function up to its first wait before the scheduler hears of it.
- `both!` needs `run_with!` around it, and ends the program without.
