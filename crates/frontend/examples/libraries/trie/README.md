# trie

Store string keys and look up all keys under a prefix, or all stored prefixes
of a string.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    trie: "../src/trie"
  }
}

import trie {Trie}

expect (
  words = Trie.empty.insert("tea", 7).insert("ten", 2)
  words.with_prefix("te") == [("tea", 7), ("ten", 2)] &
    words.longest_prefix("tense") == Ok(("ten", 2))
)
```

`with_prefix` lists stored keys beginning with a query; `prefixes` does the
reverse and lists stored keys that begin the input, shortest first. Matching
uses the actual UTF-8 spelling without case folding or normalization.

## Examples

- [`segment.fn`](examples/segment.fn): Segment text with a dictionary.
- [`lookup.fn`](examples/lookup.fn): Look up keys and scan prefixes.

[API source](src/trie.fn).
