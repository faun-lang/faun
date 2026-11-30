# roman

Read and write canonical Roman numerals from 1 through 3,999.

## Usage

The snippet assumes `roman` is declared in `package.uses`.

```ruby ignore
import roman {RomanNumeral}

expect RomanNumeral.from_nat(1994).map_ok(RomanNumeral.to_str) == Ok("MCMXCIV")
expect RomanNumeral.from_str("xlii").map_ok(RomanNumeral.to_nat) == Ok(42)
expect RomanNumeral.from_nat(0) == Err(OutOfRange)
```

The parser accepts either all uppercase or all lowercase. It rejects mixed
case and noncanonical forms such as `IIII` or `IC`. `to_str` writes uppercase
and `to_lower` writes lowercase.

## Examples

- [`basic.fn`](examples/basic.fn): Convert input numbers and numerals in both directions.

[API source](src/roman.fn).
