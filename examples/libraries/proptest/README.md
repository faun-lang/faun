# proptest

Test a law against generated inputs, and find a simple input that breaks it.

```ruby ignore
expect check(.list(20, .nat(100)), |xs| xs.reverse() == xs).passed()
       |
       Falsified([0, 1])
```

A generator is a function that draws a value from a `Source` and returns the
source to draw from next. Faun does not store functions, so there is no type of
generators to combine. Write a section such as `.list(20, .nat(100))`, or a
function that draws the parts of a record in turn.

Shrinking needs no code from the caller. The source records each choice that a
generator makes, as a number from zero to a limit. After a failure, the library
deletes and lowers those choices and runs the generator on them again. So every
input it tries is one that the generator can draw, and a record or a tree
shrinks as well as a list does. This is the design of
[Hypothesis](https://github.com/HypothesisWorks/hypothesis). In a generator of
your own, draw the simplest case with the lowest number.

A run tests 100 inputs and draws the same ones each time, so a test that passes
keeps passing until the code or the generator changes. Pass `check_with` another
seed or more inputs to search further. Passing does not prove the law. The
input found after a failure always breaks the law, but shrinking has a limit of
work and may miss a simpler one.

To test a library, put its laws in a package of their own, as in
[`trie`](../trie/tests/properties.fn). A law in the library's source would make
every program that uses the library depend on `proptest`.

## Examples

- [`basic.fn`](examples/basic.fn): Test laws that hold and laws that do not.
- [`heap`](../heap/tests/properties.fn): Compare a sequence of pushes and pops
  with a sorted list.
- [`trie`](../trie/tests/properties.fn): Compare a structure with a simpler one.

[API source](src/proptest.fn), [generators](src/source.fn).
