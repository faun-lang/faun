# proptest

Test a property against reproducible generated inputs and shrink the first
counterexample.

Record the seed to repeat a run. A failed verdict has both the original value
and the result of shrinking. Shrinking tries candidates in the order supplied
and has a limit of steps, so the value it finds may not be the smallest one that
fails. A passing verdict means that the property held for the values drawn. It
does not prove the property.

## Examples

- [`basic.fn`](examples/basic.fn): Test two true laws and a false one.

[API source](src/proptest.fn).
