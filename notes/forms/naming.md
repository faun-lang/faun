# Naming

This note owns how Faun names what a type or a library offers: the
standard library's conventions for conversions, questions, fallbacks and
errors, and where a library's names live. Rust's
[API guidelines](https://rust-lang.github.io/api-guidelines/naming.html)
are the nearest counterpart. Where Faun differs, this note says why.

## Conversions

Name a conversion by the source or destination type, unless the caller is
choosing a particular way to lose information:

- `T.of_x(x) -> T` builds a `T` from an `x`, always: `Int.of_nat`,
  `U64.of_u8`.
- `T.from_x(x) -> Result(T, …)` builds a `T` from an `x` where one fits,
  checked: `U8.from_nat`, `Nat.from_str`, `F64.from_nat`.
- `t.to_x() -> X` is an `X` from a `t`: `to_str`, `to_nat`, `to_list`,
  `to_bits`. A new numeric `to_*` preserves the numeric value. The older
  `U64.to_u8` and `U64.to_u32` wrap. Use the destination's `wrap` in new
  code.

```ruby
expect U8.wrap(300) == 44
expect U8.from_nat(300) == Err(TooBig)
expect Nat.from_str("42") == Ok(42)
expect U8.wrap(300).to_nat() == 44
```

- Use `wrap` for deliberate modular reduction, not for clamping, rounding
  or arbitrary bit masks. Put it on the destination: `U8.wrap(word)` keeps
  the low eight bits, and changing the destination changes the modulus, not
  the spelling.
- Use `from_` when a value must fit: it returns an `Err` that says why, and
  does not wrap or round.
- Use `of_` for exact conversions such as `Int.of_nat`. Some existing `of_`
  operations lose information: the word types' `of_nat` wraps, and
  `F64.of_nat` and `F64.of_int` round. Prefer `wrap` for new modular
  conversions.
- The word types' `wrap` accepts a source with `to_nat : a -> Nat`. A
  `to_nat` is an exact natural value, never a clamp, a rounded
  approximation or an absolute value. `Int` has none: a negative value has
  no exact natural value.
- `to_str` is also how a value prints itself: `"${value}"` calls it, and
  `Printable(a)` requires it.

### A conversion is an interface

A generic function requires a conversion by name, in a `where` clause, and
takes every type that has one. So a conversion's name is an interface that
a type opts into:

```ruby
Level : Nat.(
  from_nat : Nat -> Result(Level, [TooHigh])
  from_nat(n) if n <= 9 then Ok(Level(n))
  from_nat(_) -> Err(TooHigh)

  rung : Level -> Nat
  rung(Level(n)) -> n
)

# `n` as whatever `otherwise` is, or `otherwise` where its type rejects it.
made : (Nat, a) -> a where a.from_nat : Nat -> Result(a, e)
made(n, otherwise) -> a.from_nat(n).ok_or(otherwise)

expect made(7, Level(1)).rung() == 7
expect made(12, Level(1)).rung() == 1
expect made(300, U8.wrap(1)) == 1
expect made(20, -1) == 20
```

- Offer the checked `from_x` beside an `of_x` that cannot fail. The two are
  redundant for a caller who knows the type. `from_x` is what generic code
  can require of every type, narrow or not.
- Where the conversion cannot fail, return an empty error, `Result(T, [])`.
  The signature then says that it never rejects, as `Int.from_nat`'s does.
- Let each type reject with its own error. A bound leaves it a variable,
  `Result(a, e)`.
- `from_nat` is also what a numeral calls. A numeral where an `Int` or a
  word is expected is the value that type's `from_nat` returns, evaluated
  at compile time ([numbers](../values/numbers.md)). Only the prelude's
  integers take a numeral: a `from_nat` on a library's type does not make
  `3` a `Level`.

There is no `as_` and no `into_`. Rust distinguishes a borrowed view,
`as_`, a copy, `to_`, and a conversion that takes ownership, `into_`.
Faun's types contain no borrows and its memory reuses what nothing else
references, so the three are one, `to_`.

## Questions, fallbacks and failures

- `is_x` asks a yes-or-no question: `is_empty`, `is_ok`, `is_digit`,
  `is_nan`.
- A lookup that may find nothing returns a `Result`, `list.get(i)` and
  `map.get(key)`, and has no twin that takes a fallback. The fallback is
  `Result`'s, `list.get(i).ok_or(0)`, so every lookup has it, and `?`, `|`
  and `map_ok` too, without each collection repeating them.
- `x_or(fallback)` returns the value, or the fallback where there is none:
  `ok_or`, `err_or`.
- `update(key, change)` changes the value at a key or an index by a
  function, and leaves a container without one unchanged: `Map.update`,
  `SortedMap.update`, `List.update`. `update_or(key, missing, change)`
  changes `missing` where there is nothing.
- `try_x` is the version of `x` that stops at the first `Err`: `try_map`,
  `try_fold`.
- `checked_x` is the version of an operator's method that returns an `Err`
  where `x` returns a value that could hide a mistake: `3 - 5` is 0, and
  `3.checked_sub(5)` is `Err(Negative)`.
- `x_unchecked` is the version of `x` that skips a check its caller has
  already made, and returns a plain value where `x` returns a `Result`:
  a chess position's `play_unchecked` takes a move from its own
  `legal_moves`, where `play` checks any move. Its doc comment says what
  the caller must guarantee. Faun has no panics, so breaking that returns a
  meaningless value, never a crash. A library offers one only where the
  check costs more than the work it guards, and only beside the checked
  `x`.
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

A public function belongs in a type's namespace only if it takes or
returns a value of that type, including one inside a `Result`. That test is
a filter: a function that mentions the type still needs a reason to be
there.

The `crc` library exports `crc32(bytes)` as a free function. It takes
`List(U8)` and returns `U32`. `Crc32` is the state for incremental
checksums and is not in that call's signature, so the call is not
`Crc32.crc32(bytes)`.

A library's other functions are exported plainly, `export {encode,
decode}`, and imported by name. Where two libraries export one name, the
importer renames one, `import base64 {encode: base64_encode}`. A library
does not prefix its names, nor declare a type only to contain them. Which
file a type belongs in is in
[modules](modules.md#dividing-a-library).

## Prefer composition to combined methods

If a proposed function is two ordinary operations, and the composition
makes the arguments clearer, keep the composition. Write `base.pow(exponent)
% modulus`, not `base.pow_mod(exponent, modulus)`: the compiler fuses the
two. Do not rely on an optimization that does not exist. If the composed
form has an impractical cost, keep the combined operation until the
compiler handles it.

Keep a combined operation when it names a distinct task or promises
something the composition does not. `crc32(bytes)` is the whole-message
checksum, and its caller need not know how incremental state is
represented. `fma(a, b, c)` rounds once, unlike `a * b + c`.

## Open questions

- **How to name existing rounded conversions.** The word types have `wrap`
  for modular conversions. Float rounding is a separate policy, and the
  names for `F64.of_nat` and similar functions are open.
- **Whether `Str.is_ascii` and `Str.is_utf8` should remain** beside
  `Str.from_ascii(bytes).is_ok()`. Compare the generated code size of both
  forms on small targets such as the 6502 first.
