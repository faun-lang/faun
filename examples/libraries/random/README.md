# random

Draw repeatable pseudorandom numbers, choose from a list or shuffle it with
PCG32.

Each draw returns the generator to draw from next. To draw from the old one again
repeats the draw. `choice` and `shuffle` take a 32-bit draw modulo the size, so
where the size does not divide 2^32 the first elements are very slightly more
likely. Draw secrets from `host.entropy` instead.

## Examples

- [`choice.fn`](examples/choice.fn): Pick one item from arguments.
- [`shuffle.fn`](examples/shuffle.fn): Shuffle with a repeatable seed.
- [`deal.fn`](examples/deal.fn): Deal a deck seeded by host entropy.
- [`basic.fn`](examples/basic.fn): Draw words from a seed on stdin.

[API source](src/random.fn).
