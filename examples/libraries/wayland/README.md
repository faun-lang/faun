# wayland

A window on a Wayland compositor. It shows pixels that a program computes, and
reports the keys, pointer and buttons.

The API and its `expect` examples are in [`src/`](src).

## Decisions

- Wayland is a binary protocol over a Unix socket, so this library implements it
  in Faun. The host on x86-64 Linux gives only its `Display`, which is a
  connection to the compositor and memory to share with it. A static binary
  without libc can open a window.
- The state of a window is a value. A pure function takes the state and a
  message from the compositor, and returns the new state and the requests to
  send, so it is tested without a compositor. The effects only read and write
  bytes.
- A frame is written to shared memory with one write. The memory is not mapped,
  so the program has no address for it. Two buffers alternate, so the program
  writes to one while the compositor reads the other.
- Each call returns the window with its new state, for the next call. The window
  contains the connection, so it is closed exactly once.
- Once a window is open, its methods never wait. The host's `Watcher` reports
  when the compositor has sent something, so a program can wait for windows,
  sockets and timers in one loop, as the [poller](../poller/README.md) does.
- The events are the same as those of every host's window. A key is its USB HID
  usage, so a program reads keys in the same way on every system.

## Limits

- A key that is not in the library's table is reported as 65536 more than its
  Linux code. `Text` is never reported, because composing text needs the keymap.
  The compositor passes the keymap as a descriptor, which the library's reads
  drop.
- The compositor draws the title bar and border. GNOME and Weston draw none for
  a window that does not draw its own.
- The pointer is an arrow if the compositor offers shapes by name. Otherwise it
  keeps the shape it had when it entered the window.
- A picture has one pixel for each of the compositor's units, so a dense screen
  shows it magnified.
- Only the first seat is used, and only its pointer and keyboard.
- Linux only.

## Examples

- [`examples/gradient.fn`](examples/gradient.fn) draws a moving gradient
  until the window is asked to close, or for the number of frames in its
  argument: `faun run examples/gradient.fn 120`.
