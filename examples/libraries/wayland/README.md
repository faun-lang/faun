# wayland

A window on a Wayland compositor that shows pixels a program computed and
reports the keys, pointer and buttons.

The API and its `expect` examples are in [`src/`](src).

## Decisions

- **The protocol is a library, not part of the host.** Wayland is a binary
  protocol over a Unix socket, so the host on x86-64 Linux gives only its
  `Display`: a connection to the compositor and memory to share with it. A
  static binary with no libc opens a window.
- **Each message's effect on the window is pure.** A window's state is a
  value, and what each event does to it is a function from the state and
  the message to a new state and the requests to send, tested without a
  compositor. The effects only move bytes.
- **A frame is written to shared memory with one write,** and never mapped,
  so the program holds no address. Two buffers alternate, so the program
  draws into one while the compositor reads the other.
- **The window is threaded through each call,** since its state is a value
  that each event changes. It contains the connection, so it is closed
  exactly once.
- **It never waits once it is open.** The host's `Watcher` says when the
  compositor has sent something, so a program waits for windows, sockets and
  timers in one loop, as the [poller](../poller/README.md) does.
- **The same events as every host's window.** A key is its USB
  HID usage, so a program reads keys alike on every system.

## Limits

- Keys Linux names that the table does not are reported as 65536 more than
  their Linux code. `Text` is never reported: composing text needs the
  keymap, which the compositor passes as a descriptor that a read drops.
- The title bar and border are the compositor's. GNOME and Weston draw none for a
  window that does not draw its own.
- The pointer's shape is the arrow where the compositor offers shapes by name.
  Elsewhere it stays as it was when it entered the window.
- A picture has one pixel for each of the compositor's units. A dense screen
  shows it magnified.
- Only the first seat is used, and only its pointer and keyboard.
- Linux only.

## Examples

- [`examples/gradient.fn`](examples/gradient.fn) draws a moving gradient
  until the window is asked to close, or for as many frames as its argument
  says: `faun run examples/gradient.fn -- 120`.
