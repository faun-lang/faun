# random

Draw repeatable pseudorandom numbers, choose from a list or shuffle it with
PCG32.

Thread the returned generator into the next draw; reusing the old generator
repeats the draw. Choice and shuffle reduce 32-bit draws modulo the range rather than using rejection
sampling. This generator is not for cryptographic secrets.

## Examples

- [`choice.fn`](examples/choice.fn): Pick one item from arguments.
- [`shuffle.fn`](examples/shuffle.fn): Shuffle with a repeatable seed.
- [`deal.fn`](examples/deal.fn): Deal a deck seeded by host entropy.
- [`basic.fn`](examples/basic.fn): Draw words from a seed on stdin.

[API source](src/random.fn).
