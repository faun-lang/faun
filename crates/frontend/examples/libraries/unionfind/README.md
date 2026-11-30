# unionfind

Track connected components over a fixed range of integer IDs with a
disjoint-set forest.

## Usage

The snippet assumes `unionfind` is declared in `package.uses`.

```ruby ignore
import unionfind {UnionFind}

expect UnionFind.of_count(4).union(0, 2).union(1, 3).groups() ==
  [[0, 2], [1, 3]]
```

Keep the updated forest from `find` or `same` to benefit from path
compression. `root` reads without compression. Only IDs below the original
count are tracked: a union with an out-of-range ID does not join any sets. Do
not treat a `root` as a stable ID across unions.

## Examples

- [`kruskal.fn`](examples/kruskal.fn): Build a minimum spanning forest.
- [`connect.fn`](examples/connect.fn): Join scattered pairs and count components.

[API source](src/unionfind.fn).
