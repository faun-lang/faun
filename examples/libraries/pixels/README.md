# pixels

Run a program in a window, on every target that opens one.

A program is two pure functions: a step from its state and a frame's events
to its next state, and a colour for each pixel of a state. The library
passes them a window's frames and presents what they draw, so the program
never names a target and its steps are tested without a window.

The library takes any value with a window's `watch_with!`, `events!`, `present!`
and `close!`. Each target that opens windows makes one in its own way: macOS's
host opens one over AppKit, and Linux's over Wayland. So a program has an
entry for each target, named for it, a few lines that open the window and
pass it here, and its rules in a package every entry uses.

## Examples

- [`square.fn`](examples/square.fn): A game with an entry for each target.
- [`knock`](examples/knock): A window that lights up when something connects
  to a port. It waits for a window, a socket, a timer and Ctrl-C at once with
  the [poller](../poller/README.md), rather than with `run!`.
