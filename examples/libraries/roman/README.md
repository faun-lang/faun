# roman

Read and write canonical Roman numerals from 1 through 3,999.

The parser accepts either all uppercase or all lowercase. It rejects mixed
case and noncanonical forms such as `IIII` or `IC`. `to_upper` writes uppercase
and `to_lower` writes lowercase.

## Examples

- [`basic.fn`](examples/basic.fn): Convert input numbers and numerals in both directions.

[API source](src/roman.fn).
