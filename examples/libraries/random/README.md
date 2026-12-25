# random

Draw repeatable pseudorandom numbers, choose from a list or shuffle it with
PCG32.

Pass the returned generator to the next draw. Using the old one again repeats
the draw. `choice` and `shuffle` take a 32-bit draw modulo the range, so some
results can be slightly more likely than others. Draw cryptographic secrets
from `host.entropy` instead.

## Examples

- [`choice.fn`](examples/choice.fn): Pick one item from arguments.
- [`shuffle.fn`](examples/shuffle.fn): Shuffle with a repeatable seed.
- [`deal.fn`](examples/deal.fn): Deal a deck seeded by host entropy.
- [`basic.fn`](examples/basic.fn): Draw words from a seed on stdin.

[API source](src/random.fn).
