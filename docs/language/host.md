# The host API

A program reaches the machine only through its host. This note gives the reasons
for the shape of each contract, and the plans for new ones. The code is in
[`library/targets`](../../library/targets).

## Choosing a contract

1. Write down the cheapest primitive on each family of targets: Linux system
   calls, macOS, Windows's libraries, WASI, a browser, and a board or the 6502.
2. Promise only what all of them guarantee. A target that would need a loop, a
   thread or a shadow structure to do it omits the contract.
3. Keep the host simple and add the stronger guarantees in Faun. A host's write
   may be partial, for example, and one loop in Faun writes the rest.
4. Split a capability if someone might want to grant only half of it. Reading a
   clock and drawing random bytes are separate for this reason.
5. Say which behaviour is not portable, such as case in file names.

These rules apply to every contract:

- The system reads and writes a program's bytes in place, with no copy at the
  boundary.
- Every call returns, so the program runs its own loop. The platform never calls
  into Faun.
- Each operation has its own small row of errors, and `?` joins them.
  Reuse [error tags](../STYLE.md#error-tags) for the same cause across
  targets. `Other(Nat)` contains a platform code that has no tag.
- A program uses a capability through its methods, so a test can pass a fake.
- The notes on a capability that grants more than its name suggests begin with
  that, as those on `Programs` and `Sound` do.
- An operation that can succeed only once consumes its handle. A state with
  other operations is another type.
- An operation that consumes a value either closes it on failure, or returns it
  in the error if the program could still use it. Its comment says which.
- If a system cuts off or drops something without an error, the host returns
  one, as for a datagram longer than the program asked for.
- When the hardware sets the pace, an event says exactly what the next call may
  do, as `Draw` and `Needs` do.
- A started program inherits no file or connection unless the command names it.

## What is built

| Contract                            | Linux | macOS | Windows | WASI | sim65 |
| ----------------------------------- | ----- | ----- | ------- | ---- | ----- |
| arguments, streams, printing, files | yes   | yes   | yes     | yes  | yes   |
| clocks, entropy, the environment    | yes   | yes   | yes     | yes  |       |
| TCP, UDP, the watcher, stopping     | yes   | yes   |         |      |       |
| directories                         | yes   |       |         |      |       |
| other programs, pipes               | yes   |       |         |      |       |
| windows of pixels, keys, pointer    | yes   | yes   |         |      |       |
| sound                               | yes   |       |         |      |       |
| cores, workers, channels            | yes   |       |         |      |       |
| [tasks](../tasks.md)                | yes   | yes   |         |      |       |

The NES has a picture and a controller, and the board has pins and a timer.

**Streams**

- A read returns `End` at the end of the input. An empty list there could be
  mistaken for a short read.
- Arguments are bytes, and `Nat.from_utf8` reads a number from them directly.
- On every target but sim65, writing to a broken pipe returns
  `Error(BrokenPipe)`, and no signal ends the program.
- The host does not buffer. A `Reader` is a value that contains the bytes that
  were read and not yet returned. Each read returns the reader to continue with.
- `read_all!`, `read_text!` and `read_lines!` read to the end of the input, and
  `write!` and `write_pieces!` write all that they are passed. `read_some!`,
  `write_some!` and `write_some_pieces!` may move fewer bytes than asked.
  `read_some!` returns the bytes, and the other two return how many were written.
- `map_lines!` and `flat_map_lines!` take a pure function from a line to the lines
  to write. They write lines together, and always before a read that may wait, so
  a person or another program can answer each line. The program has no buffer to
  flush. `fold_lines!` computes a value from the lines, and `each_line!` runs an
  effect on each.
- `Stdin.read_line!` is for asking a person a question. It takes nothing after
  the line, so any other read can follow. If questions needed a `Reader`, a
  program could drop it between two of them. That works at a terminal, where
  each read returns one line, and loses lines from a pipe.
- The standard streams wait, even if another program that shares one has set it
  never to wait.
- To stop at the end of a line, `read_line!` reads a byte at a time. That takes
  2 s for 10 MB from a pipe on Linux, where a `Reader` takes 10 ms. Only `Stdin`
  has the method, since nobody types into a file or a socket. A Windows console
  is read a typed line at a time instead, because a read of one byte cannot
  return a character of several.
- `Reader` is for input that is not all lines, such as a header and a body.
- Join a read to a list with `concat`. If nothing else uses the list, the compiler
  reads into the list's own storage. `faun emit storage --facts` shows where each
  read puts its bytes.

**Files**

- A name is relative to where the program starts. A name with a zero byte returns
  `Error(Malformed)` and is not passed to the system. A path that leaves the
  working directory returns `Error(Escapes)`, or `Error(Denied)` on macOS 15.
  On sim65 the check covers absolute paths and `..` components only. macOS must
  be version 15.4 or later. An older one still runs the program, but follows a
  link that leaves the directory.
- A program can be started with a standard stream closed. Its files and
  connections never take that stream's number, so what it prints cannot end up
  in one of them.
- The type of an open file says how it was opened: `open!` returns an `InputFile`,
  `open_output!` an `OutputFile` and `open_edit!` an `EditFile`. Each has only the
  methods that work on a file opened that way.
- `rename!` replaces what is at the new path in one step, so a program that
  writes a new file and renames it over the old one never leaves half a file.
  `rename!` and `remove!` act on a link itself. They do not flush the disk, so call
  `sync!` before renaming if a power cut must not lose the new contents. The
  [save](../../examples/libraries/save/README.md) library does both.
- `read_at!` and `write_at!` take an offset, and do not change where the next
  sequential read starts. sim65 has neither, since its system only reads and
  writes in order.
- The methods of a `Directory` take a name of one part and do not follow links, so
  a walk cannot leave its tree.

**Time and chance**

- `Timestamp` is wall time and may go backwards. `Instant` never does. It has
  meaning only within one run, and a program cannot read its number.
- `sleep_until!` takes a deadline, so a loop does not drift. A signal does not
  shorten it. If its [task](../tasks.md) is told to stop, it and `sleep!` return
  `Error(Stopped)` early.
- `Entropy` returns random bytes from the system. Draw every secret from it. For
  anything repeatable, seed a generator once and stay pure.

**The environment**

- `host.environment!()` returns the variables the program was started with, as a
  value. Nothing sets a variable. `insert` returns another environment, to start a
  program with.
- It often holds secrets, so a library sees it only when it is passed it, and
  `keep` returns one with only the variables named. It has no `inspect`, so printing
  a record that contains it is an error.
- Names are looked up as text, and values are bytes, since a path on Linux need not
  be UTF-8. On Windows, names that differ only in case are the same.

**Other programs**

- `Programs` grants more than every other capability together: what it starts may
  open any file and connect anywhere. Pass it to nothing that needs less.
- A command says everything a program is started with: its name, a list of arguments,
  its environment and its directory. Each stream is `Null`, `Inherited`, a file or a
  pipe. No other descriptor is open in it, no signal is blocked and `SIGPIPE` ends it,
  as programs expect.
- Arguments are never one string to split, so nothing needs quotes. `shell` runs a
  script, and passes what varies as `"$1"`.
- `run!` feeds and collects all three streams at once, as reading two pipes in turn
  deadlocks. It finishes when the program ends, even if something that program left
  running still holds its output open.
- `start!` returns a `Process`, a resource. `close!` kills it and waits for it, so none
  is left as a zombie, and forgetting it is an error.
- Passing a file or an end of a pipe to `start!` consumes it. So a program cannot keep
  its own copy of the end that writes, and then wait for ever for the end of input.
- A `Process` has a descriptor, so a watcher reports its end as it does a socket.
- How a program ended is `Exited(U8)` or `Killed(Nat)`, since on Linux a signal is not
  an exit status. A target without signals has another type.

**Sockets**

- Listening, connecting and datagrams are three capabilities, so a program that
  is passed only the first can serve and cannot call out.
- The type of a socket says whether its operations wait. Those of a `TcpStream`
  do. `watch_with!` consumes it and returns a `WatchedTcpStream`, whose operations
  return `Error(WouldWait)` instead. So blocking code has no `WouldWait` to
  handle, and code with many sockets cannot block on one.
- A connection that is still being made is a `ConnectingTcpStream`. Its `finish!`
  returns the stream, the same attempt again, or the error. The system reports the
  error only once, so a stream that never connected must not be one that a program
  can read.
- A watched listener's `accept!` and `start!` take the watcher and a key. So
  every stream that never waits has a watcher, and a program never has to check
  one in a loop.
- These types are for a program that uses the watcher itself. A program that uses
  the poller opens a `TcpStream` or a `TcpListener`, and then has only its id.
- `receive!` takes the length of the longest datagram wanted, and returns
  `Error(TooLong)` for a longer one. Every system would cut it off without an
  error.
- A listener at `::` also accepts IPv4 clients, with addresses such as
  `::ffff:a.b.c.d`. An address has no zone, so a program cannot reach a link-local
  one that needs an interface.
- `read_onto!` reads onto the end of a list it is passed and returns it, so one
  buffer serves a whole connection. `write_some_pieces!` sends a head and a body
  without joining them.

**Many at once**

- The host's only way to wait for many things is a watcher. A program registers
  each thing with its own `watch_with!`, under a key that the program picks, and
  the watcher returns the keys of what changed.
- The watcher reports each change once, so a socket is registered once in its
  life. In return a program must use what changed until an operation returns
  `Error(WouldWait)`, or reads or writes less than was asked. `epoll` and `kqueue`
  work this way. On Windows the socket's operation asks for the next report each
  time it returns either, which costs a system call.
- `is_ended` and `is_urgent` report when a short read doesn't mean that nothing is
  left: the end is still to be read, or a read stopped at urgent data. A program
  then reads until `Error(WouldWait)`.
- The [poller](../../examples/libraries/poller/README.md) library does this for
  a program. It owns the sockets, performs the operations in turn and returns each
  finished one as an event, so a busy socket does not keep the others waiting.
- The program names a socket by its id, a plain value that it can copy and use as
  a key. So it can receive on a connection and send on it at once, and a server
  stores no socket. In return the checker no longer sees that each is closed.
  Using the id of a closed socket is an error, and closing the poller closes the
  rest.
- The poller performs operations on sockets and standard input, which it owns. For
  anything else, such as a window, it only reports that something changed, and the
  program keeps the thing and calls it. So a target can add a new kind of thing to
  wait for with just a `watch_with!`. It needs a source in the poller only if its
  bytes should take turns with the sockets'.
- A program stores a value with each operation, which says what to do next. In
  a language with `async` the compiler generates that value, and in Faun the
  program defines it. [Tasks](../tasks.md) are the exception, where the compiler
  does generate it. Protocol libraries are pure functions, and runners such as
  the server of [websocket](../../examples/libraries/websocket/README.md) hide the
  events.
- `StopRequests` is a capability, because it lets a program ignore a request to
  stop. Once the value that its `watch_with!` returns is closed, the next Ctrl-C
  ends the program.

**Other processors**

- `host.cores` computes pure functions on other processors. `run!` and `map!` wait
  for the result, and `start!` returns a `Job` to join later. Since a pure function
  returns the same wherever it runs, none of them can fail: where the system has no
  thread, the function is computed at once by the thread that asked.
- `host.workers` starts functions with effects, and opens channels to them.
  `Workers.start!` returns an error where there is no thread, as an effect cannot be
  done elsewhere without the program knowing.
- Threads share nothing, so no count is atomic. The value, what the function
  captures and the result are each copied. A list of bytes, of `U32`, `U64`, `F32`
  or `F64` is copied as one block. A value that occurs twice in another is copied
  twice, so one with much sharing can grow.
- A resource crosses as the value a worker starts with or in a message, and whoever
  sends it no longer has it. A function that captures one is rejected.
- A `Job`, a `Worker` and each end of a channel have a `watch_with!`, so a loop that
  waits for sockets waits for them too. `is_done!` asks without waiting.

**Windows**

- Each target opens a window differently. The host on macOS calls AppKit. The one
  on Linux has only a connection to the Wayland compositor and memory to share
  with it, and the [wayland](../../examples/libraries/wayland/README.md) library
  implements the protocol.
- Both kinds of window have the same four methods, and none of them waits.
  `events!` returns what has happened, `present!` shows a picture, `close!`
  closes the window, and `watch_with!` has a watcher report when there may be
  events. So one loop waits for windows, sockets, timers and Ctrl-C.
- `Draw` is an event, sent once the window can show another picture. A game
  presents one each time. An editor keeps the latest `Draw` until something has changed,
  and sleeps meanwhile. `present!` returns an error for a picture that cannot be
  shown, such as one of an earlier size.
- `Draw` comes from the compositor on Linux, as often as the screen is refreshed and
  never while the window is hidden. On macOS a timer sends sixty a second.
- The [pixels](../../examples/libraries/pixels/README.md) library runs a pure
  program in any value with those methods.
- A picture is a `List(U32)` with one `0xAARRGGBB` for each pixel. One system call
  copies it to the memory that the compositor reads, which takes a millisecond for
  1920 by 1080. In return a program never gets the address of the shared memory.
- Sizes are in the system's units, which a dense screen magnifies.
- A key held when the window loses the keyboard is reported as released.
- AppKit reads its events from a run loop, so with a window open the watcher
  waits in that loop, and its kqueue wakes the loop. A program without a window
  waits on the kqueue alone and never loads AppKit.
- The target handles AppKit's callbacks itself. The close button, for example,
  adds itself to an array that `events!` reads. While a person resizes or moves
  the window, AppKit runs its own loop and `events!` does not return.
- A window is a resource on both, so a program closes it exactly once. On Linux
  it contains a connection, and on macOS the AppKit objects that it owns.

**Sound**

- The system says how many frames it needs, and the program sends them. A callback
  would need Faun to run on a thread that must not be late.
- So a stream has a window's shape. `events!` returns `Needs(count)`, the room there
  is now, and `play!` takes that many frames or fewer. `watch_with!` lets one loop
  wait for both.
- `play!` takes all the frames or none. It never waits, and never queues more than
  the stream's latency.
- `Underrun` says that frames came too late and silence was heard.
- `finish!` lets what was played be heard, and the event `Finished` says when it was.
  `close!` drops it.
- A frame is a left and a right `F32`, which every system mixes. The number of
  frames per second is the program's choice, and the system converts it.
- Linux's host only connects to the sound server, PulseAudio or PipeWire. The
  [pulse](../../examples/libraries/pulse/README.md) library speaks its protocol.
  So `Sound` grants all that the server allows, recording too, and a program passes
  a library a stream rather than `Sound`.

**A program for several targets**

- It has an entry for each target: a file that defines `main!`, opens what that
  target has, and calls the modules that every entry shares. Faun has no
  conditional compilation, so a module means the same on every target.

**A console**

- Effects write memory, and an interrupt routine below Faun copies it to the
  picture in the time the hardware allows.
- Waiting for a frame blocks, so a game is one effect that calls itself last.

## Decided for what comes next

- **Files:** every target with files will have directories. There will be no
  working directory, absolute paths, `mmap` or locks.
- **Networking:** resolving names is a capability of its own, `Names`.
  `names.addresses!(name, within)` returns a list of addresses, in the order to try
  them, or `NoSuchName`, `TimedOut`, `Unavailable` or `Other`. It finds what other
  programs on the machine find, so macOS asks the system's resolver. Linux has none
  outside a C library, so there it reads `/etc/hosts` and `/etc/resolv.conf` and
  asks those servers with the [dns](../../examples/libraries/dns/README.md) library's
  code. It waits, so a program with a poller calls it before, or uses the library.
  TLS and HTTP are libraries.
- **Other programs on macOS and Windows:** [as specified
  below](#starting-programs-on-macos-and-windows).
- **Sound on other targets:** the same contract. macOS's audio queue calls back on
  the run loop that a window's program already waits in. Windows signals an event
  and reports how much room there is. The NES makes sound from its own channels and
  takes no frames, so it has another contract. Recording is a capability of its own.
- **Graphics:** a target may offer more layers, each on its own: a GPU contract
  shaped like WebGPU, and the platform's native graphics. Drawing and widgets are
  libraries.
- **C libraries:** a target wraps them and copies data at the edge. Pointers,
  layouts and callbacks do not reach a program.

Directories come first, then resolving names, then other programs, and then what
needs C symbols.

## Starting programs on macOS and Windows

Neither is built. Each keeps the names `Programs`, `run!`, `start!`, `Process` and
`close!`, and has its own types where the system differs.

**macOS** has Linux's types.

- `start_program!` is one call of `posix_spawn`, which returns the error of a program
  that does not start. Its flags are `POSIX_SPAWN_SETSIGDEF` with `SIGPIPE`,
  `POSIX_SPAWN_SETSIGMASK` with an empty mask, and `POSIX_SPAWN_CLOEXEC_DEFAULT`, which
  closes everything not named.
- Its file actions are `adddup2` for each stream, `addinherit_np` for an inherited one,
  and `addchdir_np` for the directory. The last came with macOS 10.15.
- The search of `PATH` stays in Faun. `posix_spawnp` searches this program's `PATH`, not
  the one the command names.
- `pipe` has no flag that closes its ends in other programs. That is safe without one, as
  every program is started with `POSIX_SPAWN_CLOEXEC_DEFAULT`.
- A `Process` contains a process number, since macOS has no descriptor for one. The number
  stays the program's own until it is waited for, so only `close!` waits with `wait4`, and
  every other method asks with `waitid` and `WNOWAIT`.
- A watcher registers `EVFILT_PROC` with `NOTE_EXIT`. Registering a program that has
  ended returns `ESRCH`, and no event follows. So `watch_with!` must have its key reported
  at once, by an `EVFILT_USER` event.
- `run!` waits on a kqueue for its pipes and the program together.

**Windows** has types of its own.

- `Command` has `arguments: List(Str)`, since names are UTF-16. A second field,
  `CommandLine(Str)` in place of the list, is for a program that splits its command line
  itself, such as `cmd.exe`.
- `Status` is `U32`, with no case for a signal. A program that was killed ended with the
  number that whoever killed it chose. `request_stop!` does not exist.
- The path always goes in `lpApplicationName`. If it is null, a path with spaces may start
  another program. The search of `PATH` is in Faun, over the command's environment, and
  adds `.exe` to a name without a dot. A `.bat` or `.cmd` file returns
  `Error(NotExecutable)`, since `cmd.exe` reads its arguments by rules of its own.
- An argument is quoted if it is empty or contains a space, a tab or `"`. Before a `"`,
  and before the closing quote, each backslash is doubled. A `"` becomes `\"`. The name of
  the program is always quoted, and has no escapes. The line has at most 32767 units,
  and `CreateProcessW` may write to it, so it is a copy.
- The environment is UTF-16, sorted by name without regard to case, each entry ended by a
  zero and one more at the end, with `CREATE_UNICODE_ENVIRONMENT`.
- Handles are inherited only by `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`, with
  `bInheritHandles` true. Each stream is duplicated as inheritable for the call and closed
  after it. A list may not repeat a handle.
- `run!` starts the program in a job, by `PROC_THREAD_ATTRIBUTE_JOB_LIST`. `close!` on a
  `Process` ends only that program, as on Linux.
- Anonymous pipes cannot be waited for. `run!` needs named pipes opened with
  `FILE_FLAG_OVERLAPPED`, and an I/O completion port, which the watcher will need too.
  Build the watcher first.

## Open questions

- Should a Linux program that uses a graphics driver be loaded by the system's
  dynamic linker, as every program is on macOS? Such a driver is a C library and
  has no protocol. Any other program would stay one static file.
- Should every blocking call take a deadline? Connecting and the poller have
  them now.
- Should a target for browsers, which cannot block, call the program once for
  each event?
- Should `exit!` offer only success and failure on targets with no codes?
