# combinatorics

Generate permutations, combinations and Cartesian powers of a list.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    combinatorics: "../src/combinatorics"
  }
}

import combinatorics {permutations, combinations}

expect combinations([1, 2, 3], 2) == [[1, 2], [1, 3], [2, 3]]
expect permutations([1, 2], 2) == [[1, 2], [2, 1]]
```

Selections are by input position, so repeated input values can give repeated
output lists. A selection of length zero gives one empty list. These functions
build the whole result; keep the input and selection length small.

## Examples

- [`basic.fn`](examples/basic.fn): Compare all four ways to select two elements.

[API source](src/combinatorics.fn).
