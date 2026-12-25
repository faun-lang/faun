# pixels

Run a program in a window, on every target that can open one.

A program is two pure functions. One takes the state and a frame's events and
returns the next state. The other returns the colour of each pixel for a state.
The library passes them the window's frames and shows what they draw, so they
are the same on every target and are tested without a window.

The library takes any value with a window's `watch_with!`, `events!`, `present!`
and `close!`. The host on macOS opens a window over AppKit, and on Linux the
[wayland](../wayland/README.md) library opens one. So a program has a short
entry for each target, named after it, which opens the window and passes it to
this library. The program's rules are in a package that every entry uses.

## Examples

- [`square.fn`](examples/square.fn): A game with an entry for each target.
- [`knock`](examples/knock): A window that lights up when something connects
  to a port. It waits for a window, a socket, a timer and Ctrl-C at once with
  the [poller](../poller/README.md), rather than with `run!`.
