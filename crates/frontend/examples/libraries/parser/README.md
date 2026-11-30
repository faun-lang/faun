# parser

Parse bytes with an explicit cursor, or apply the same sequence of reads to
every chunk.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    parser: "../src/parser"
  }
}

import parser {Input}

pair(text) -> Input.from_str(text).lines().nat()?.skip_byte('x')?.nat()?.finish()

expect pair("3x14\n2x5\n") == Ok([(3, 14), (2, 5)])
expect pair("3x14!").is_err()
```

Use `parse_all` for a single value and `finish` for `split` input when
trailing bytes should be errors. `nat` consumes an initial run of ASCII
digits, without skipping whitespace. `lines` drops one final empty chunk;
`split` keeps empty chunks.

## Examples

- [`basic.fn`](examples/basic.fn): Parse two numbers per line.

[API source](src/parser.fn).
