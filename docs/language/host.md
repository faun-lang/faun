# The host API

What a program may ask of the machine, why each contract has its shape, and
what comes next. [`std/targets`](../../std/targets) has what is built.

## Choosing a contract

1. **Write down the cheapest primitive on each family:** Linux system calls,
   macOS, Windows's libraries, WASI, a browser, and a board or the 6502.
2. **Take what all of them guarantee.** A target that would need a loop, a
   thread or a shadow structure to do it omits the contract.
3. **Keep the host weak and put strength in Faun.** A write may be partial.
   Writing everything is a loop in Faun, written once.
4. **Split a capability where someone would grant only half,** such as
   reading a clock and drawing random bytes.
5. **Name what is not portable,** such as case in file names.

And in every contract:

- **Bytes cross where they lie,** with no copy at the boundary.
- **Every call returns.** The program owns its loop. No platform callback
  enters Faun.
- **Each operation has its own small row of errors.** `?` joins them.
  `Other(Nat)` keeps the platform's code for a log.
- **Capabilities are used by their methods,** so a test can pass a fake.

## What is built

| Contract                            | Linux | macOS | Windows | WASI | sim65 |
| ----------------------------------- | ----- | ----- | ------- | ---- | ----- |
| arguments, streams, printing, files | yes   | yes   | yes     | yes  | yes   |
| clocks, entropy                     | yes   | yes   | yes     | yes  |       |
| TCP serving, the watcher, signals   | yes   | yes   |         |      |       |
| directories                         | yes   |       |         |      |       |
| windows of pixels, keys, pointer    | yes   | yes   |         |      |       |

The NES has a picture and a controller, and the board has pins and a delay.

**Streams**

- A read returns `End`, since an empty list could be a short read.
- Arguments are bytes. `Nat.from_utf8` reads a number from them directly.
- A broken pipe is `Error(BrokenPipe)` everywhere, and never a signal.
- The host does not buffer. A `Reader` is a value that holds what was read
  and not yet returned, and each read returns the reader to continue with.
- `read_all!`, `read_text!`, `read_lines!`, `write!` and `write_pieces!` do the
  whole job. `read_some!`, `write_some!` and `write_some_pieces!` may move
  fewer bytes than asked, and return what they moved.
- `map_lines!` and `flat_map_lines!` take a pure step from a line to the lines
  to write, so a program has no buffer to flush. They write lines together,
  and always before a read that may wait, so a person or another program can
  answer each line. `fold_lines!` writes nothing, and `each_line!` runs any
  effect.
- `Reader` is for input that is not all lines, such as a header and a body.
- Join a read to a list with `concat`. The compiler reads into the list's
  own storage where nothing else holds it, and `faun emit storage` says where
  each read lands.

**Files**

- A name is relative to where the program starts and cannot leave it, by
  `..`, a leading `/` or a link.
- A mode is one tag, not flags.
- A `Directory` takes names of one part and does not follow links, so a walk
  cannot leave its tree.

**Time and chance**

- `Timestamp` is wall time and may go backwards. `Instant` only increases,
  means something within one run, and shows no number.
- `sleep_until!` takes a deadline, so a loop does not drift.
- `Entropy` returns bytes. Draw every secret from it. For anything
  repeatable, seed a generator once and stay pure.

**Many sockets**

- The host has only a watcher, which says what is ready. The
  [poller](../../examples/libraries/poller/README.md) is a library that owns
  the sockets, performs the operations and returns each finished one as an
  event. So a program cannot touch a socket while an operation is under way.
- The value kept with an operation says what to do next. That is what `async`
  generates and Faun writes down. Protocol libraries are pure steps, and
  runners such as [http](../../examples/libraries/http/README.md) hide the
  events.
- `Signals` is a capability, since keeping a program from stopping is
  authority over it.

**Windows**

- Each target opens a window its own way. macOS's host calls AppKit. Linux's
  has only a connection to the Wayland compositor and memory to share with it,
  and the [wayland](../../examples/libraries/wayland/README.md) library speaks
  the protocol.
- What they share is four methods, and none waits. `events!` returns what has
  happened, `present!` shows a picture, `close!` closes the window, and
  `watched!` has a watcher say when there may be events. So one loop waits for
  windows, sockets, timers and signals.
- `Draw` is an event, sent once the window can show another picture. A game
  presents one each time. An editor presents when something changed, and sleeps
  between.
- The [pixels](../../examples/libraries/pixels/README.md) library runs a pure
  program in anything with those methods.
- A picture is a `List(U32)`, one `0xAARRGGBB` to a pixel, which the system
  reads as it lies. A program never holds the address of shared memory.
- AppKit reads its events from a run loop, so with a window open the watcher
  waits in that loop, and its kqueue wakes the loop. A program without a window
  waits on the kqueue alone and never loads AppKit.
- AppKit's callbacks stop in the target. The close button adds itself to an
  array that `events!` reads.
- A window is a resource on both. On Linux it contains a connection, and on
  macOS the AppKit objects it owns, so a program closes it exactly once.

**A program for several targets**

- It has an entry for each: a file that defines `main!`, opens what that target
  has, and calls the modules every entry shares. There is no conditional
  compilation, so a module means the same on every target.

**A console**

- Effects write memory, and an interrupt routine below Faun copies it to the
  picture in the time the hardware allows.
- Waiting for a frame blocks, so a game is one effect that calls itself last.

## Decided for what comes next

- **Environment:** a snapshot with a pure lookup, and nothing to set.
- **Files:** reads and writes at an offset, types that differ for reading and
  writing, and atomic replacement as a library over `rename`. No working
  directory, absolute paths, `mmap` or locks.
- **Networking:** resolving, connecting and UDP are separate capabilities.
  TLS and HTTP are libraries.
- **Processes:** a complete description and no `fork`. Nothing is inherited
  unless it says so. One call runs a child and collects its output, since
  reading two pipes in turn deadlocks.
- **Audio:** the program pushes frames when the poller asks. A render
  callback would need Faun to run on a real-time thread.
- **Graphics:** more layers that a target may offer separately: a GPU
  contract shaped like WebGPU, and what is native. Drawing and widgets are
  libraries.
- **C libraries:** wrapped inside a target, copying at the edge. No
  pointers, layouts or callbacks reach a program.

The order: environment and files, then UDP and connecting, then processes,
and then what needs C symbols.

## Open questions

- Whether a deadline belongs on blocking calls, and not only on the poller's.
- Whether a connection splits into halves that read and write separately.
- Whether a target for browsers, which cannot block, calls the program once
  for each event.
- Whether `exit!` offers only success and failure on targets with no codes.
