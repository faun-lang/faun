# proptest

Test a property against reproducible generated inputs and shrink the first
counterexample.

Record the seed to repeat a run. A failed verdict retains both the original
value and the result of shrinking. Shrinking tries candidates in the order
supplied and has a step budget; the value found is not necessarily a global
minimum. A passing verdict covers the cases drawn, not a proof of the
property.

## Examples

- [`basic.fn`](examples/basic.fn): Test two laws and shrink a deliberate counterexample.

[API source](src/proptest.fn).
