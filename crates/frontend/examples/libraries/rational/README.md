# rational

Work with exact fractions using arbitrary-width numerators and denominators.

Fractions are reduced with a positive denominator. Constructing a fraction
with a zero denominator, dividing by zero or taking the reciprocal of zero
returns zero. Check for zero yourself if it means invalid input in your
application.

## Examples

- [`egyptian.fn`](examples/egyptian.fn): Write a fraction as a sum of unit fractions.
- [`harmonic.fn`](examples/harmonic.fn): Compute a harmonic number and approximate a square root.

[API source](src/rational.fn).
