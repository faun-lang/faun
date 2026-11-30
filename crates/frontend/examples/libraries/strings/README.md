# strings

Find patterns and compare sequences of bytes, Unicode scalars, or any
equatable elements.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    strings: "../src/strings"
  }
}

import strings {find_all, occurrences, text_distance}

expect find_all([1, 1, 1], [1, 1]) == [0, 1]
expect occurrences("héhé", "é") == [1, 4]
expect text_distance("café", "cafe") == 1
```

Search includes overlapping matches. `occurrences` reports UTF-8 byte offsets;
an empty pattern matches each byte position plus the end. `text_distance`
counts Unicode scalars, not graphemes, and does not normalize text.

## Examples

- [`search.fn`](examples/search.fn): Search and compare sequences in a larger input.

[API source](src/strings.fn).
