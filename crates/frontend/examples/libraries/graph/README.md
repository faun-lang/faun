# graph

Build directed and undirected graphs and run walks, connectivity and
shortest-path algorithms.

Nodes are zero-based indices; keep names and other data in a separate list.
`from_edges` treats its count as a minimum, growing it to cover endpoints. Use
`dijkstra` or `astar` for natural-number weights and `bellman_ford` for signed
weights. See [the algorithm contracts](src/graph.fn) for graph requirements
and error cases.

## Examples

- [`roads.fn`](examples/roads.fn): Route through a named road network.
- [`grid.fn`](examples/grid.fn): Search a graph whose edges are computed on demand.
- [`components.fn`](examples/components.fn): Group people by connected component.
- [`route.fn`](examples/route.fn): Compare Dijkstra and A* on a grid.

[API source](src/graph.fn).
