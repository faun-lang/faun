# memoize

Reuse results of pure computations in a memo table you pass explicitly.

On a hit `memoize` skips the computation and returns the recorded value. On a
miss it records the result in the table the computation returns. Keep that new
table, and include everything that distinguishes results in the key: `context`
is only passed to the computation on a miss.

## Examples

- [`basic.fn`](examples/basic.fn): Check cache reuse and state-threaded recursion.

[API source](src/memoize.fn).
