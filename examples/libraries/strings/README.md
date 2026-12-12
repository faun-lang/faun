# strings

Find patterns and compare sequences of bytes, Unicode scalars, or any
equatable elements.

Search includes overlapping matches. `occurrences` reports UTF-8 byte offsets;
an empty pattern matches each byte position plus the end. `text_distance`
counts Unicode scalars, not graphemes, and does not normalize text.

## Examples

- [`search.fn`](examples/search.fn): Search and compare sequences in a larger input.

[API source](src/strings.fn).
