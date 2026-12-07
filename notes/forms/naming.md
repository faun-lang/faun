# Naming

This note owns how Faun names what a type or a library offers: the
standard library's conventions for conversions, questions, fallbacks and
errors, and where a library's names live, so a library reads like the
standard one. Rust's [API guidelines](https://rust-lang.github.io/api-guidelines/naming.html)
are the nearest counterpart; where Faun differs, it says why.

## Conversions

Name a conversion by the source or destination type, unless the caller is
choosing a particular way to lose information:

- `T.of_x(x) -> T` makes a `T` from an `x`, always: `Int.of_nat`,
  `U64.of_u8`.
- `T.from_x(x) -> Result(T, …)` makes a `T` from an `x` where one fits,
  checked: `U8.from_nat`, `Nat.from_str`, `F64.from_nat`.
- `t.to_x() -> X` is an `X` from a `t`: `to_str`, `to_nat`, `to_list`,
  `to_bits`. For new numeric conversions, use plain `to_*` only when the
  numeric value is preserved. The older `U64.to_u8` and `U64.to_u32` wrap
  for compatibility; use the destination's `wrap` in new code.

```ruby
expect U8.wrap(300) == 44
expect U8.from_nat(300) == Err(TooBig)
expect Nat.from_str("42") == Ok(42)
expect U8.wrap(300).to_nat() == 44
```

- Use `wrap` for deliberate modular reduction, not for clamping, rounding
  or arbitrary bit masks. Put it on the destination: `U8.wrap(word)`
  retains the low eight bits, and changing the destination changes the
  modulus, not the spelling. A library's cyclic type should document its
  modulus and representative range.
- Use `from_` when a value must fit: it returns `Err` with why, rather
  than wrapping or rounding.
- Use `of_` for exact value conversions such as `Int.of_nat`. Some
  existing `of_` operations lose information: the word types' `of_nat`
  wraps, and some float conversions, such as `F64.of_nat` and
  `F64.of_int`, round. For new modular conversions prefer the explicit
  `wrap`.
- The word types' `wrap` accepts a source with `to_nat : a -> Nat`.
  Document `to_nat` as an exact natural value, never a clamp, a rounded
  approximation or an absolute value. `Nat.to_nat` is the identity;
  `Bool.to_nat` already gives 0 and 1 and therefore qualifies. For a domain
  type with a numeric identifier but no natural value, name the projection
  for what it returns and call it explicitly. `Int` does not qualify:
  negative values have no exact natural projection.
- `to_str` is also how a value prints itself: `"${value}"` calls it, and
  `Printable(a)` asks for it.

### A conversion is an interface

A generic function asks for a conversion by name, in a `where` clause, and
takes every type that has one. So a conversion's name is an interface a
type opts into, and offering one makes the type usable in more places:

```ruby
Level : Nat.(
  from_nat : Nat -> Result(Level, [TooHigh])
  from_nat(n) if n <= 9 then Ok(Level(n))
  from_nat(_) -> Err(TooHigh)

  rung : Level -> Nat
  rung(Level(n)) -> n
)

# `n` as whatever `otherwise` is, or `otherwise` where its type refuses.
made : (Nat, a) -> a where a.from_nat : Nat -> Result(a, e)
made(n, otherwise) -> a.from_nat(n).ok_or(otherwise)

expect made(7, Level(1)).rung() == 7
expect made(12, Level(1)).rung() == 1
expect made(300, U8.wrap(1)) == 1
expect made(20, -1) == 20
```

- Offer the checked `from_x` beside an `of_x` that cannot fail. The two
  are redundant for a caller who knows the type and writes `Int.of_nat(n)`,
  and that is fine: `from_x` is what generic code can ask of every type,
  narrow or not. `Nat`, `Int` and the words all have a `from_nat`.
- Where the conversion cannot fail, answer an empty error, `Result(T, [])`:
  the signature then says it never rejects, as `Int.from_nat`'s does.
- Let each type reject with its own error. A bound leaves it a variable,
  `Result(a, e)`, so a caller that names the type sees the type's reasons
  and generic code handles any.
- `from_nat` is also what a numeral asks. A numeral where an `Int` or a
  word is wanted is the value that type's `from_nat` returns, evaluated
  where it is compiled ([numbers](../values/numbers.md)). Only the
  prelude's integers take a numeral: a `from_nat` on a library's type
  makes it one more type `made` takes, and does not make `3` a `Level`.

There is no `as_` and no `into_`. Rust tells a borrowed view, `as_`, from
a copy, `to_`, and from a conversion that takes ownership, `into_`; Faun's
types hold no borrows and its memory reuses what nothing else holds, so
the three are one, `to_`.

## Questions, fallbacks and failures

- `is_x` asks a yes-or-no question: `is_empty`, `is_ok`, `is_digit`,
  `is_nan`.
- A lookup that may find nothing returns a `Result`, `list.get(i)` and
  `map.get(key)`, and has no twin that takes a fallback: the fallback is
  `Result`'s, `list.get(i).ok_or(0)`, so every lookup gets it, and
  `?`, `|` and `map_ok` too, without each collection repeating them.
- `x_or(fallback)` returns the value, or the fallback where there is none:
  `ok_or`, `err_or`.
- `update(key, change)` changes what a key or an index holds by a
  function, and leaves a container without one unchanged, as `remove`
  does a map and `put` a list: `Map.update`, `SortedMap.update`,
  `List.update`. `update_or(key, missing, change)` changes `missing`
  where there is nothing.
- `try_x` is the version of `x` that stops at the first `Err`: `try_map`,
  `try_fold`.
- `checked_x` is the version of an operator's method that returns an `Err`
  where `x` returns a value that could hide a mistake: `3 - 5` is 0, and
  `3.checked_sub(5)` is `Err(Negative)`.
- `x_unchecked` is the version of `x` that skips a check its caller has
  already made, and returns a plain value where `x` returns a `Result`:
  a chess position's `play_unchecked` takes a move from its own
  `legal_moves`, where `play` checks any move. Its doc comment says what
  the caller must guarantee. With no panics, breaking that returns a value
  whose returns mean nothing, never a crash; a library offers one only
  where the check costs more than the work it guards, and only beside the
  checked `x`.
- A failure is a tag named by its cause, never text: `TooBig`,
  `Malformed`, `OutOfBounds`, `Missing`, `NotAscii`. Callers match on it,
  and two libraries rejecting for one reason may share a word.
- A constant is a value on its type: `Nat.zero`, `Str.empty`.
- A verb names a function that does something, `encode`, `split`, `sort`;
  a noun names what it returns, `len`, `keys`, `first`. Neither takes a
  `get_` prefix.

## Operators

An operator is a method, `a | b` calling `a.or(b)`, so naming a method
`add`, `mul`, `or` and the rest gives a type the symbol too. Give one only
where it has one obvious meaning: closed, two of a type returning that
type, or else with the one partner the type is plainly used with, as a
price is scaled by a number. Where several meanings are natural, name them
instead. [Operators](operators.md) owns the conventions and their laws.

```ruby
expect (Nat.from_str("x") | Nat.from_str("7")) == Ok(7)
expect Nat.from_str("x").ok_or(0) == 0
```

`Result`'s `or` is the first `Ok`, closed as `|` is everywhere else; the
fallback to a plain value, which returns another type, is `ok_or`.

## Where names live

A public function should normally live in a type's namespace only if it
takes or returns a value of that type, including a value inside a result
such as `Result(T, Error)`. A receiver method works on a value of the
type, as `crc.update(bytes)` does. A constructor belongs on the type it
makes, as `Crc32.resume(value)` does. The signature test is a filter: a
function that happens to mention the type still needs a reason to live
there.

The `crc` library exports `crc32(bytes)` as a free function. It takes
`List(U8)` and returns `U32`; `Crc32` is the state for incremental
checksums, not part of that call's public signature. Its use inside the
implementation is no reason to spell the call `Crc32.crc32(bytes)`.

A library's other functions are exported plainly, `export {encode,
decode}`, and imported by name. Where two libraries export one name, the
importer renames one, `import base64 {encode: base64_encode}`; a library
does not prefix its names for it, nor declare a type only to hold them.
In a call, a capitalised word before a dot is a type and a lowercase
one a value. Which file a type lives in is the modules note's to say:
[a module for each type](modules.md#dividing-a-library), behind a root
that exports the library's surface.

## Prefer composition to combined methods

Start with operations callers can read and combine. If a proposed
function is just two ordinary operations and the composition makes the
arguments clearer, keep the composition. Write
`base.pow(exponent) % modulus`, not `base.pow_mod(exponent, modulus)`.
Faun's compiler fuses the recognized operations when the remainder is
the power's only use in the same block. Do not count on an optimization
that does not exist: if the composed form has an impractical cost, keep
the explicit operation until the compiler handles it.

For example, prefer `Str.from_ascii(bytes).is_ok()` to a separate
`Str.is_ascii(bytes)` predicate, and the corresponding `from_utf8` form
for UTF-8. Keep `Str.from_ascii`: it rejects non-ASCII input and needs
only a byte-range check, not the full UTF-8 validator. Before removing a
byte predicate, compare the generated code size of both forms on small
targets such as the 6502. If composition costs materially more, keep a
standalone byte predicate rather than putting it on `Str`.

Keep a combined operation when it names a distinct task or promises
something the composition does not. `crc32(bytes)` is the whole-message
checksum; its caller need not know how incremental state is represented.
`fma(a, b, c)` rounds once, unlike `a * b + c`, so fusion would change
the result.

## Open questions

- **How to name existing rounded conversions.** The word types now have
  `wrap` for modular conversions. Float rounding is a separate policy;
  the names and migration for `F64.of_nat` and similar functions remain
  open.
