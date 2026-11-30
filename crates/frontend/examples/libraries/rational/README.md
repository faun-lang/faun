# rational

Work with exact fractions using arbitrary-width numerators and denominators.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    rational: "../src/rational"
  }
}

import rational {Rational}

expect Rational.of_parts(1, 2) + Rational.of_parts(1, 3) ==
  Rational.of_parts(5, 6)
expect Rational.of_parts(6, -4).to_str() == "-3/2"
```

Fractions are reduced with a positive denominator. Constructing a fraction
with a zero denominator, dividing by zero or taking the reciprocal of zero
returns zero. Check for zero yourself if it means invalid input in your
application.

## Examples

- [`egyptian.fn`](examples/egyptian.fn): Write a fraction as a sum of unit fractions.
- [`harmonic.fn`](examples/harmonic.fn): Compute a harmonic number and approximate a square root.

[API source](src/rational.fn).
