# trie

Store string keys and look up all keys under a prefix, or all stored prefixes
of a string.

Matching uses the actual UTF-8 spelling without case folding or normalization.

## Examples

- [`segment.fn`](examples/segment.fn): Segment text with a dictionary.
- [`lookup.fn`](examples/lookup.fn): Look up keys and scan prefixes.

[API source](src/trie.fn).
