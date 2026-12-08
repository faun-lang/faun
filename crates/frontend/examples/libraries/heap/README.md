# heap

Use a binary min-heap as a priority queue: the smallest key comes out first.

The order of entries tied on key is unspecified. Use
[leftist](../leftist/README.md) if you need to merge queues.

## Examples

- [`basic.fn`](examples/basic.fn): Run jobs in priority order.
- [`sort.fn`](examples/sort.fn): Sort an input through the heap.

[API source](src/heap.fn).
