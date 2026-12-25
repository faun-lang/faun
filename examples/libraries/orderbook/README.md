# orderbook

Match limit orders by price, then time, as an exchange's matching engine
does, after Rust's [lobster](https://github.com/benburk/lobster) and its
`FlatLevelBook`.

The book takes any order type with an identifier, a quantity, a price and a
side, and changes only the quantity of an order. Each operation returns its
result with the new book, as `Lru.get` does. A caller who uses only the returned
book avoids copying it. For the same reason, a failed cancel or reduction
returns the unchanged book with its result, and not an `Error` alone.

Prices are stored in a sorted list for each side, the best price last, so the
book suits markets with few active price levels. Orders are stored in slots that
are linked into a queue for each level, so a cancel removes one without
searching its level.

## Examples

- [`replay.fn`](examples/replay.fn): Replay one of lobster's benchmark
  traces and print the checksum its Rust benchmark prints.

[API source](src/orderbook.fn).
