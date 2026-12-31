# Tasks as steps

A prototype of a smaller model for [tasks](../../docs/tasks.md), as a host of its own for
x86-64 Linux. A program runs as it is written until it calls `both!`, `first!` or
`within!`, which start a loop that ends with them. A call that waits means the same in and
outside a loop.

```sh
cargo build --release -p faun
prototypes/steps/run.sh prototypes/steps/examples/echo.fn
```

| File                                     | Has                                                             |
| ---------------------------------------- | --------------------------------------------------------------- |
| [system.fn](host/system.fn)              | the requests, the `Step` type and the raw system calls          |
| [proactor.fn](host/proactor.fn)          | requests under keys, and their answers, over `epoll`            |
| [tasks.fn](host/tasks.fn)                | `both!`, `first!`, `within!` and the loop that runs tasks       |
| [streams.fn](host/streams.fn)            | files and connections                                           |
| [echo.fn](examples/echo.fn)              | a server and two clients on one thread                          |
| [stopping.fn](examples/stopping.fn)      | tasks that are told to stop, and close what they opened         |
| [simulated.fn](examples/simulated.fn)    | a driver of the program's own, whose clock skips to the next wait |
| [proactor.fn](examples/proactor.fn)      | the proactor by itself                                          |

## How a call waits

A target names the constructor that a call becomes in a loop. The body is what the call does
outside one, where nothing else could run meanwhile:

```ruby ignore
read! : (Handle, Nat) => Result(List(U8), Fault) where Waits(Read)
read!(Handle(number), count) -> received!(Raw(number), count)

Step : [
  Done(Bool, Wrapped),
  Read(U32, Nat, Rest(Result(List(U8), Fault))),
  …
]
```

The constructor has the arguments and then the rest of the task. `Rest(answer)` says which
answer the task waits for, so `resume_task!` cannot pass it another. A handle is a
resource that the task still owns, so the request has its number.

The compiler follows calls to find the functions that can wait, and splits them there. To
see the result, run

```sh
COMMAND=emit prototypes/steps/run.sh barb prototypes/steps/examples/two_reads.fn --after pausing
```

The functions as written are kept beside the split ones, for calls outside a loop.
`run_both!` is a request too, and its body is the loop:

```ruby ignore
run_both! : (Step, Step) => (Wrapped, Wrapped, Bool) where Waits(Both)
run_both!(one, two) -> turns!(paired!(new(Proactor.open!({})), 0, one, two, Finish)) is …
```

So a program that never calls it has no loop and no split functions in it.

The rest of a task is data: a constructor for each place that waits, with the locals that
are read later and what the caller does next.

## The marks

- `where Waits(Read)`: a call is the request `Read` in a task.
- `where Waits`: it waits for its argument. The checker uses both to reject two tasks that
  wait for one resource.
- `where Consumes(Handle)`: it consumes its argument, which makes the type a resource.
- `where Blocks`: it may stop the thread. A task that calls it gets a warning.

The existing hosts use `Consumes` and `Waits` in place of the names `close!`, `release!`,
`pack`, `wrap` and `wait_…!`. The optimizer still knows `close!`, `poll!` and
`wait_readable!` by name.

## Open

- Each `both!` outside a loop opens an `epoll` and closes it again.
- A driver can drop the rest of a task, or resume it twice. `Consumes(Rest(answer))` on
  `resume_task!` should rule that out, but the checker then rejects this loop, which keeps
  tasks in maps and lists.
- `proactor.fn` takes the numbers of handles, so a program could pass one that it does not
  own.
- `start_task!`, `resume_task!`, `wrap` and `unwrap` are still found by name.
- Reading a file blocks the thread, since `epoll` rejects files. `io_uring` would fix it.
- The checker does not see two tasks that both read standard input.
- Nothing in a type says that a function waits.
- There are no shared states, threads, `all!` or `each_at_once!`.
- A list of pairs of a number and a key made the compiler panic in `encode_field`
  (`src/machine/src/ir/lower/stored.rs`). `simulated.fn` keeps a list of answers instead.
