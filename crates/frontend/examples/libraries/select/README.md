# select

Find ranked elements without sorting the whole list, or use the sibling
sorting helpers.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    select: "../src/select"
  }
}

import select {select, median, smallest}

expect select([5, 1, 4, 2], 2) == Ok(4)
expect median([5, 1, 4, 2]) == Ok(2)
expect smallest([5, 1, 4, 2], 2) == [1, 2]
```

Ranks start at zero. `select` returns `Err(OutOfBounds)` for an invalid rank.
`median` takes the lower middle and returns `Err(Empty)` for no elements.
`smallest` returns all available elements in order if you ask for more than
the list holds.

## Examples

- [`rank.fn`](examples/rank.fn): Compare rank, radix sort, merge sort and inversions.

[API source](src/select.fn).
