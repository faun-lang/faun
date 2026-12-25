# leftist

Use a persistent min-heap with a merge operation for combining priority
queues.

A new version of the tree shares its unchanged parts with the earlier one, and
a merge walks only the right spines. Prefer [heap](../heap/README.md)
for a list-backed queue that does not need merging.

## Examples

- [`sort.fn`](examples/sort.fn): Sort with the mergeable heap.

[API source](src/leftist.fn).
