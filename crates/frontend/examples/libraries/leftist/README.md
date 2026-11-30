# leftist

Use a persistent min-heap with a merge operation for combining priority
queues.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    leftist: "../src/leftist"
  }
}

import leftist {Leftist}

expect Leftist.empty.push(3, "later").merge(Leftist.empty.push(1, "now"))
  .to_list() == [(1, "now"), (3, "later")]
```

`pop` returns the entry and the remaining heap. Both `peek` and `pop` return
`Err(Empty)` on an empty heap. The tree shares unchanged parts with earlier
versions; merge walks only the right spines. Prefer [heap](../heap/README.md)
for a list-backed queue that does not need merging.

## Examples

- [`sort.fn`](examples/sort.fn): Sort with the mergeable heap.

[API source](src/leftist.fn).
