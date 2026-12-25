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

## What is built

| Contract                            | Linux | macOS | Windows | WASI | sim65 |
| ----------------------------------- | ----- | ----- | ------- | ---- | ----- |
| arguments, streams, printing, files | yes   | yes   | yes     | yes  | yes   |
| clocks, entropy                     | yes   | yes   | yes     | yes  |       |
| TCP, UDP, the watcher, stopping     | yes   | yes   |         |      |       |
| directories                         | yes   |       |         |      |       |
| windows of pixels, keys, pointer    | yes   | yes   |         |      |       |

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
  On sim65 the check covers absolute paths and `..` components only.
- The type of an open file says how it was opened: `open!` returns an `InputFile`,
  `open_output!` an `OutputFile` and `open_edit!` an `EditFile`. Each has only the
  methods that work on a file opened that way.
- `rename!` replaces what is at the new path in one step, so a program that
  writes a new file and renames it over the old one never leaves half a file.
  `rename!` and `remove!` act on a link itself. They do not flush the disk, so a
  power cut can still lose what was just written.
- `read_at!` and `write_at!` take an offset, and do not change where the next
  sequential read starts. sim65 has neither, since its system only reads and
  writes in order.
- The methods of a `Directory` take a name of one part and do not follow links, so
  a walk cannot leave its tree.

**Time and chance**

- `Timestamp` is wall time and may go backwards. `Instant` never does. It has
  meaning only within one run, and a program cannot read its number.
- `sleep_until!` takes a deadline, so a loop does not drift.
- `Entropy` returns random bytes from the system. Draw every secret from it. For
  anything repeatable, seed a generator once and stay pure.

**Sockets**

- Listening, connecting and datagrams are three capabilities, so a program that
  is passed only the first can serve and cannot call out.
- The type of a socket says whether its operations wait. Those of a `TcpStream`
  do. `watch_with!` consumes it and returns a `WatchedTcpStream`, whose operations
  return `Error(WouldWait)` instead. So blocking code has no `WouldWait` to
  handle, and code with many sockets cannot block on one.
- `duplicate!` returns another stream of the same connection, so that one part of a
  program can send while another receives.
- `read_onto!` reads onto the end of a list it is passed and returns it, so one
  buffer serves a whole connection. `write_some_pieces!` sends a head and a body
  without joining them.

**Many at once**

- The host's only way to wait for many things is a watcher. A program registers
  each thing with its own `watch_with!`, under a key that the program picks, and
  the watcher returns the keys of what changed.
- The watcher reports each change once, so a socket is registered once in its
  life. In return a program must use what changed until it returns
  `Error(WouldWait)`.
- The [poller](../../examples/libraries/poller/README.md) library does this for
  a program. It owns the sockets, performs the operations in turn and returns each
  finished one as an event. So a program cannot touch a socket while an operation
  is under way, and a busy socket does not keep the others waiting.
- A program stores a value with each operation, which says what to do next. In
  a language with `async` the compiler generates that value, and in Faun the
  program defines it. Protocol libraries are pure functions, and runners such as
  [http](../../examples/libraries/http/README.md) hide the events.
- `StopRequests` is a capability, because it lets a program ignore a request to
  stop. Once the value that its `watch_with!` returns is closed, the next Ctrl-C
  ends the program.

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
  presents one each time. An editor presents when something changed, and sleeps
  between. `present!` returns an error for a picture that cannot be shown, such as
  one of an earlier size.
- The [pixels](../../examples/libraries/pixels/README.md) library runs a pure
  program in any value with those methods.
- A picture is a `List(U32)` with one `0xAARRGGBB` for each pixel, which is the
  format that both systems read. A program never gets the address of the shared
  memory.
- AppKit reads its events from a run loop, so with a window open the watcher
  waits in that loop, and its kqueue wakes the loop. A program without a window
  waits on the kqueue alone and never loads AppKit.
- The target handles AppKit's callbacks itself. The close button, for example,
  adds itself to an array that `events!` reads.
- A window is a resource on both, so a program closes it exactly once. On Linux
  it contains a connection, and on macOS the AppKit objects that it owns.

**A program for several targets**

- It has an entry for each target: a file that defines `main!`, opens what that
  target has, and calls the modules that every entry shares. Faun has no
  conditional compilation, so a module means the same on every target.

**A console**

- Effects write memory, and an interrupt routine below Faun copies it to the
  picture in the time the hardware allows.
- Waiting for a frame blocks, so a game is one effect that calls itself last.

## Decided for what comes next

- **Environment:** a program gets a snapshot with a pure lookup, and cannot set
  a variable.
- **Files:** a library will replace a file atomically with `rename`, and every
  target with files will have directories. There will be no working directory,
  absolute paths, `mmap` or locks.
- **Networking:** resolving names is a capability of its own. TLS and HTTP are
  libraries.
- **Processes:** a program describes the whole child, and there is no `fork`. The
  child inherits only what the description names. One call runs a child and
  collects its output, since reading two pipes in turn deadlocks.
- **Audio:** the program pushes frames when the poller asks. A render
  callback would need Faun to run on a real-time thread.
- **Graphics:** a target may offer more layers, each on its own: a GPU contract
  shaped like WebGPU, and the platform's native graphics. Drawing and widgets are
  libraries.
- **C libraries:** a target wraps them and copies data at the edge. Pointers,
  layouts and callbacks do not reach a program.

Environment and files come first, then resolving names, then processes, and then
what needs C symbols.

## Open questions

- Should every blocking call take a deadline? Connecting and the poller have
  them now.
- Should a target for browsers, which cannot block, call the program once for
  each event?
- Should `exit!` offer only success and failure on targets with no codes?
