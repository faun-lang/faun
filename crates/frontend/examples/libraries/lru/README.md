# lru

Keep a small, bounded cache and evict the least recently used entry when it
fills.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    lru: "../src/lru"
  }
}

import lru {Lru}

expect (
  cache = Lru.empty(2).put(1, "one").put(2, "two")
  (found, touched) = cache.get(1)
  found == Ok("one") & touched.put(3, "three").keys() == [3, 1]
)
```

Keep the cache returned by `get` to record the access. A miss returns
`Err(Missing)` and leaves the cache unchanged. A cache with zero room stores
nothing. Reads and writes scan the cache, so this is for small capacities.

## Examples

- [`basic.fn`](examples/basic.fn): Count hits in a space-separated input.

[API source](src/lru.fn).
