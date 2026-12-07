# parser

Parse bytes with an explicit cursor, or apply the same sequence of reads to
every chunk.

Use `parse_all` for a single value and `finish` for `split` input when
trailing bytes should be errors. `nat` consumes an initial run of ASCII
digits, without skipping whitespace. `lines` drops one final empty chunk;
`split` keeps empty chunks.

## Examples

- [`basic.fn`](examples/basic.fn): Parse two numbers per line.

[API source](src/parser.fn).
