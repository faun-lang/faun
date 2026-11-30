# proptest

Test a property against reproducible generated inputs and shrink the first
counterexample.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    proptest: "../src/proptest",
    random: "../../random/src/random"
  }
}

import proptest {Verdict, gen_nat, shrink_nat}
import random {Pcg32}

draw(random) -> gen_nat(random, 100)

expect Verdict.forall(30, Pcg32.seed(7), draw, |n| n <= 100, shrink_nat).passed()
```

Record the seed to repeat a run. A failed verdict retains both the original
value and the result of shrinking. Shrinking tries candidates in the order
supplied and has a step budget; the value found is not necessarily a global
minimum. A passing verdict covers the cases drawn, not a proof of the
property.

## Examples

- [`basic.fn`](examples/basic.fn): Test two laws and shrink a deliberate counterexample.

[API source](src/proptest.fn).
