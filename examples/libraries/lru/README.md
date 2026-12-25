# lru

Keep a small, bounded cache and evict the least recently used entry when it
fills.

Keep the cache returned by `get` to record the access. A cache with a
capacity of zero stores no entries. Reads and writes scan the cache, so use it
for small capacities.

## Examples

- [`basic.fn`](examples/basic.fn): Count hits in a space-separated input.

[API source](src/lru.fn).
