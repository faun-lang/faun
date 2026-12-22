# orderbook

Match limit orders by price, then time, as an exchange's matching engine
does, after Rust's [lobster](https://github.com/benburk/lobster) and its
`FlatLevelBook`.

The book takes any order type with an identifier, a quantity, a price and a
side, and changes nothing of an order but its quantity. Each operation
returns its result beside the book, as `Lru.get` does, so a caller who keeps
only the returned book never makes the book be copied. A failed cancel or
reduction returns the book unchanged rather than an `Error` in its place, for
the same reason.

Prices are kept in a sorted list per side, best last, so the book suits
markets with few active price levels. Orders sit in slots linked into a
queue per level, so a cancel unlinks one without searching its level.

## Examples

- [`replay.fn`](examples/replay.fn): Replay one of lobster's benchmark
  traces and print the checksum its Rust benchmark prints.

[API source](src/orderbook.fn).
