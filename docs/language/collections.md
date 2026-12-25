# Strings, lists and maps

All of these are ordinary Faun in [`library`](../../library). Each file's
signatures and `expect` lines are the reference.

## `Str`

A `Str` contains valid UTF-8. It is a `List(U8)` behind a private constructor.
`Str.from_utf8` checks bytes and turns them into text, and `to_utf8` returns the
bytes of a text. Data that may not be text stays a `List(U8)`, as in the host's
streams and arguments.

- A `Str` has no index and no slice, because a position could count bytes,
  scalars or graphemes. Split at a separator, drop a prefix, or work on the
  bytes. `size` counts bytes. `pad_start` and `pad_end` count Unicode scalars.
- `split_once` splits at the first separator only. `"a=b=c".split_once("=")`
  gives `Ok({before: "a", after: "b=c"})`. A missing or empty separator gives
  `Error(Missing)`. Use `split` for all the pieces.
- `compare` uses byte order, which is the same as Unicode scalar order. It
  differs from a dictionary's: `"Zebra" < "apple"`.

A string literal may span lines. It keeps each line break and every space,
including the indentation. A line break is `\n`, whether the file ends its lines
with LF, CRLF or CR.

`"${x}"` inserts a `Str` as it is, and any other value as its `inspect()`. Write
`\$` for a dollar sign that shouldn't start an interpolation. To pad a value
that isn't a `Str`, interpolate it first: `"${n}".pad_start(7)`. The expression
can't contain a `"`, a `{`, a `'}'` or a comment, which lets one regular
expression match a whole string literal. Bind such a value to a name on the line
above.

`inspect` writes a value as Faun source does. A string in a list is in quotes,
so `["a", "b, c"]` cannot be misread. Faun has no second method for display. A
type that has another text format gives it a method of its own, such as
`at.to_rfc3339()`. A character is a number, so `'a'` is written `97`. Some text
is not source for the value:

- `F64.nan` is written `NaN`, and `F64.infinity` is `Infinity`.
- `Map.with_seed(9)` is written as a map without a seed.
- A type with an `inspect` of its own chooses its text.

## `List`

A list is written `[1, 2, 3]`, and `*` copies another into it, `[0, *xs, 8,
*ys]`. The compiler can reuse storage for a list with one owner
([memory](../memory.md#writing-in-place)).

- `get(i)` returns `Error(OutOfBounds)` past the end. `set` and `swap` leave
  the list unchanged there.
- `replace(i, x)` returns the displaced element and the resulting list.
  Past the end it returns `x` and the unchanged list. Either way, each
  resource, such as an open file, appears exactly once in the result.

### Mapping lists and results

`map` keeps each value the callback returns. If the callback can fail,
use `try_map` to return one `Result` for the whole operation. On a `Result`,
both methods leave an existing `Error` unchanged.

```ruby
expect ["4", "x"].map(Nat.from_str) == [Ok(4), Error(Malformed)]
expect ["4", "x"].try_map(Nat.from_str) == Error(Malformed)
expect ["4", "5"].try_map(Nat.from_str) == Ok([4, 5])

expect Ok("x").map(Nat.from_str) == Ok(Error(Malformed))
expect Ok("x").try_map(Nat.from_str) == Error(Malformed)
expect Ok("4").try_map(Nat.from_str) == Ok(4)
```

To change an `Error`, use `map_error` to transform its reason or
`set_error` to supply a fixed reason. Both leave `Ok` unchanged.

```ruby
byte = U8.from_str("256")
expect byte.map_error(|reason| InvalidByte(reason)) == Error(InvalidByte(TooBig))
expect byte.set_error(BadInput) == Error(BadInput)
```

### Keeping and dropping elements

`keep` and `drop` work from the start of the list, and `slice(start, count)`
from an index. Add `_if` to test every
element, or `_while` to stop at the first failed test. The last `1` here
shows the difference.

```ruby
xs = [1, 2, 5, 1]
expect xs.keep(2) == [1, 2]
expect xs.drop(2) == [5, 1]
expect xs.slice(1, 2) == [2, 5]
expect xs.keep_if(|n| n < 3) == [1, 2, 1]
expect xs.drop_if(|n| n < 3) == [5]
expect xs.keep_while(|n| n < 3) == [1, 2]
expect xs.drop_while(|n| n < 3) == [5, 1]
expect xs.size() == 4
expect xs.count(|n| n < 3) == 3
expect xs.keep_while(|n| n < 3).size() == 2
```

### Binary search

`bisect` finds the boundary between elements that pass a test and
those that fail. Use it only when all the matches come first. On an
ascending list, choose which side of equal values to insert on by changing
the comparison. On a descending list, reverse the comparison.

```ruby
prices = [1, 3, 3, 7]
expect prices.bisect(|n| n < 3) == 1
expect prices.bisect(|n| n <= 3) == 3
expect prices.bisect(|n| n < 4) == 3
expect [7, 3, 3, 1].bisect(|n| n > 3) == 1
```

## `Map` and `Set`

A `Map` finds its keys by hash and lists its entries in insertion order. The
order doesn't depend on the hash, so we can change the hash function. A
record, a tuple or a tag can be a key if all its parts support equality and
hashing. Two maps are equal if they have the same entries in any order.

A `SortedMap` is ordered by the key's `compare`. Its `to_list()`
returns entries in ascending key order. Both `SortedMap` and `SortedSet`
include the lower bound in `range_from(low)` and `range(low, high)`. The
second form stops before `high`.

To build a container from a list, call a function of the container:
`Map.of_list(entries)`, `SortedMap.counted(words)`, `Map.grouped(xs, key)`.
These are not methods of `List`, because the choice of container decides the
order and what a key must have.

`Map.empty` uses a fixed hash seed, and so do `Map.of_list`, `Map.grouped`,
`Map.counted`, `Set.empty` and `Set.of_list`. Anyone can find keys that collide
there. When keys come from untrusted input, start with `Map.with_seed(seed)` or
`Set.with_seed(seed)`, using a seed from the host's `Entropy`, and keep it
secret. `union`, `intersection` and `difference` return a set with the first
set's seed.

A key's `hash_into : (T, h) -> h where Hasher(h)` writes the key's parts to a
hasher. `Hasher` has no method that returns the digest, so a key can't depend on
how its parts are mixed. The words a standard type writes may change between
versions, so a `Hasher` of your own should not store digests or compare them
across versions.

A type has one `equals`, one `hash_into` and one `compare`, so every container
agrees on its keys. To compare another way, wrap the key in the standard
`Reverse`, or in a type of your own.

### Hashing

The mixer reads a key's words as the coefficients of a polynomial modulo the
prime 2^61 - 1 and evaluates it at a secret point. A word is a number, or
eight bytes of a string, and a string or list adds one for its size. A word's
top four bits do not fit below the prime with the rest, so a second secret
multiplies them. The two secrets are the 64 bits of the seed, scrambled. The
polynomial starts with a one before the first word, so that keys of different
lengths differ, and the last word is added without a multiplication.

- **What does a secret seed guarantee?** Take two different keys of up to `n`
  words, chosen without knowing the seed. They have the same digest under at
  most `n` in 2^31 seeds, since two different polynomials agree at few points.
  Among a million keys of 16 words that is about 4,000 pairs on average, too few
  to slow a map down.
- **What does it leave open?** An attacker who can time lookups closely enough
  to see which keys collide may learn about the seed. A seed also can't help a
  key whose own `hash_into` leaves out a part that its `equals` compares.
- **Why scramble the digest?** The polynomial maps evenly spaced keys to
  evenly spaced values. Without scrambling, the numbers from 0 up crowded into
  neighbouring places of the index under about 1% of seeds. The last step is
  one to one, so it adds no collisions.
- **Why not SipHash, or a folded 128-bit product?** Both were measured
  ([findings](../optimizing.md#hashing)). SipHash-1-3 also withstands an
  attacker who sees digests, but a `Map` never shows them, and it adds two to
  three times the cost. The fold costs less than the polynomial on x86-64 but
  has no such proof.

## Open questions

- A container could take its comparison as a type parameter, `Map(k, v, p)`,
  so that the key needs no wrapper. The language already allows this, but it
  adds a parameter to every signature, and we haven't needed it yet.
