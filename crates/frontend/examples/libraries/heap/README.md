# heap

Use a binary min-heap as a priority queue: the smallest key comes out first.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    heap: "../src/heap"
  }
}

import heap {Heap}

expect Heap.of_list([(3, "later"), (1, "now")]).peek() == Ok((1, "now"))
```

`pop` returns the key, value and remaining heap. Both `peek` and `pop` return
`Err(Empty)` on an empty heap. The order of entries tied on key is
unspecified. Use [leftist](../leftist/README.md) if you need to merge queues.

## Examples

- [`basic.fn`](examples/basic.fn): Run jobs in priority order.
- [`sort.fn`](examples/sort.fn): Sort an input through the heap.

[API source](src/heap.fn).
