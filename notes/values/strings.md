# Strings

This note owns `Str`, Faun's text: what a string contains, how it is
written, spliced and compared, and where text and bytes are separated.
Character literals are numerals and belong to [numbers](numbers.md). This
note covers only how they relate to text.

## What a string is

`Str` is valid UTF-8, stored as bytes behind a private wrapper:

```ruby ignore
Str : List(U8).(
  # The number of bytes, which for text beyond ASCII is more than the
  # number of characters.
  len : Str -> Nat
  len(Str(bytes)) -> bytes.len()
)
```

(Excerpt from `str.fn`.) No other module can name the wrapper, so every
`Str` came from a literal or from a method that kept it valid. Bytes become
text through `Str.from_utf8`, which returns `Err(InvalidUtf8)` for
ill-formed input, or `Str.from_ascii`. Text becomes bytes through
`to_utf8`.

Matching and splitting compare bytes. That is sound for text: no byte that
continues a character equals one that begins a character, so a match never
starts inside one. `Str` has no positional indexing or slicing. `len`
counts bytes, and `pad_start` and `pad_end` count Unicode scalars.

```ruby
expect "é".len() == 2 & "🦌".len() == 4
expect "é".pad_start(3) == "  é"
expect Str.from_utf8([0xc3]) == Err(InvalidUtf8)
expect Str.from_utf8([0xc3, 0xa9]) == Ok("é")
expect "a,b,,c".split(",").join("-") == "a-b--c"
```

`cmp` is byte order: the first differing byte decides, and a string comes
before every string that extends it. On UTF-8 that is Unicode scalar order.
It is not a collation, so `"Zebra" < "apple"` and `"10" < "9"`. `hash_into`
writes the bytes, so a `Str` is a `Map` key.

## Literals and splices

A literal is written in double quotes and may span lines, and its line
breaks are part of the text. The escapes are `\n`, `\r`, `\t`, `\0`, `\\`,
`\"`, `\'`, `\$`, and `\u{...}`, which writes any scalar by its one to six
hexadecimal digits, as Rust does.

`${value}` splices a value's text into the string: a `Str` unchanged, and
any other value by its `to_str`. A width pads the spliced text with spaces:
`${value:<12}` is that text's `pad_end(12)`, and `${value:>7}` its
`pad_start(7)`. The width is a numeral, and text already that wide is
unchanged.

```ruby
Celsius : Int.(
  to_str : Celsius -> Str
  to_str(Celsius(degrees)) -> "${degrees}°C"
)

expect "${1 + 2} and ${True}" == "3 and True"
expect "${Celsius(-4)}" == "-4°C"
expect "[${"ab":<4}|${7:>3}]" == "[ab  |  7]"
expect "${1234.5678.to_fixed(2):>9}" == "  1234.57"
expect "\u{1F98C}" == "🦌" & "\${x}".len() == 4
expect "${"ab"}" == "ab" & "ab".to_str() == "\"ab\""
expect "${["a", "b, c"]}" == "[\"a\", \"b, c\"]"
```

`Bool`, the numbers, `Str` and `List` have `to_str`. A closed record, a
tuple and a closed tag row have one without declaring it, and a declared
type derives the structural one by writing its signature alone. A value
whose type has none cannot be spliced.

A `Str`'s `to_str` writes it as a literal would: in double quotes, with
`"`, `\`, a `$` that opens `${`, and control characters escaped. So a
string among a list's elements, a tuple's members or a tag's fields reads
as one string. A generic definition that splices a value it was passed
also shows a `Str` as its text, and `x.to_str()` gives the literal.

A string in a pattern is an equality test. It never covers a type, so
clauses over strings end in a catch-all:

```ruby
verb : Str -> Nat
verb("get") -> 1
verb("put") -> 2
verb(_) -> 0
```

## Text and bytes

Where data may not be text, it stays `List(U8)`. The host's streams read
and write bytes. `read_to_str!` is the one read that validates, with
`InvalidUtf8` among its errors. The `run_stdin!` runner passes a program
its input as `List(U8)`, so a program that hashes or decodes it pays for no
check, and one that needs text calls `Str.from_utf8`.

A character literal is a numeral, its scalar value, and may be written by
number, `'\u{e9}'`. At a `U8` it must be ASCII, below 128, so `'a'` equals
the byte in `"a"`. Any other character is more than one byte in UTF-8, so
it is rejected there:

```
error: `'é'` is not one byte in UTF-8, so it cannot be a `U8`
  = note: `'é'` is 2 bytes in UTF-8: `[0xc3, 0xa9]`
  = help: write `0xe9` for the byte 233, or `"é".to_utf8()` for its encoding
```

At `Nat`, `Int` and the wider words it is its scalar value: `'é'` at a `U32`
is 233.

## Rationale

### Why is `Str` bytes behind a wrapper?

Files, terminals and networks carry UTF-8. Storing text as UTF-8 means
reading and writing it costs no conversion, and ASCII, most of what
programs compare against, is one byte for each character. The private
wrapper makes validity an invariant of one module: `from_utf8` checks once,
and every later method may assume it. Since `Str` is a `List(U8)`
underneath, it needs no primitive of its own.

The cost is that `len` is bytes, not characters, and there is no
constant-time "nth character". Grapheme clusters, which a reader calls
characters, are not modelled. Python's strings index by code point and
Swift's by grapheme cluster, and both pay for it in representation or in
time.

### Why is there no positional slice?

Text can be counted in bytes, Unicode scalars or grapheme clusters, and a
position does not say which. `Str.slice` existed for two weeks. Its indices
counted bytes but its name did not say so, and a failed cut that fell back
to empty text let the word-squares example report a match on short input.
The recourse is to split at a separator or remove a known prefix or
suffix. Where a format specifies byte offsets, use `to_utf8`, work on the
byte list, and check a piece with `Str.from_utf8` before using it as text.

### Why are splices `to_str`?

`to_str` is already how every value is written, so a splice adds no second
protocol. Faun has no traits. A splice is a method call, resolved by the
value's type as any call is, and generic code that splices requires
`to_str` through an ordinary `where` bound. Records, tuples and tag rows
have it structurally, so `"${result}"` works for an `Ok(48)` or an
`Err(Malformed)` with nothing declared.

The cost is one text per type. There is no second form for debugging, like
Rust's `{:?}`, and no format language beyond a padding width. Number
formatting is a method call inside the splice, `${x.to_fixed(2)}`.

### Why does a `Str`'s `to_str` quote it, when its splice does not?

A value inside another is written by its own `to_str`, and a bare string
there cannot be distinguished from the text around it: `["a", "b, c"]` and
`["a", "b", "c"]` both printed `[a, b, c]`, and `Ok("")` printed `Ok()`.
With one text per type, a string's text is the one that reads back as that
string, as Rust's `Debug` and Python's `repr` give. A splice builds text,
and there a string is itself.

The cost is that `${x}` and `x.to_str()` differ for a `Str`, and only for a
`Str`. A definition that writes its own `to_str` chooses: a splice for a
part shown as text, `"${degrees}°C"`, and `to_str` for one shown as a
value. A `Str`'s `to_str` also walks its bytes and builds a new string.

### Why not a second member for a value shown inside another?

Rust has `Debug` beside `Display`. In Faun every type with `to_str` would
need the second member too, and generic containers a bound on it: a second
protocol for the sake of one type. Quoting only in the `to_str` the
compiler derives for records, tuples and tags is not enough either. `List`
and `Result` are written in Faun and cannot test whether an element is a
`Str`, so a list of strings would stay ambiguous.

### Why is a splice of a `Str` decided at specialization?

Only then is its type always known. If it were decided at checking, a
generic definition that splices a value it was passed would quote a `Str`,
and the runners, which splice what a program returns, would print a
returned `Str` in quotes.

### Why `${…}` rather than `{…}`?

Braces then need no escape. JSON, CSS and code in a string need no
doubling, as they would under Python's or Rust's `{name}`:
`"body { color: ${color}; }"` reads like its output. `${` almost never
occurs in text, and `\$` escapes it where it does.

### Why must a character at a `U8` be ASCII?

A `U8` in Faun is a byte of UTF-8 text, and a byte from 128 to 255 is never
a whole character there. `'é'` at a `U8` used to be 233, which is `é` only
in Latin-1: `byte == 'é'` compiled and could never match a byte of a Faun
string, since `"é"` is `0xc3` then `0xa9`. The cost is that a program that
means the byte 233 writes `0xe9`. No program in the corpus wrote a
non-ASCII character literal at any type.

Making `'é'` at a `U8` its UTF-8 bytes was the alternative, but a character
would then be a list where a byte is expected.

### Why is `cmp` byte order rather than a collation?

A program needs one neutral order to sort strings, key a `SortedMap` and
print deterministic output. Every collation is an opinion about a locale,
case and normalization. Byte order is cheap, agrees with Unicode scalar
order, and claims nothing more. A program that needs a reader's order sorts
with `sort_on` over a key it chooses. Ori first had no string order for
this reason, and every program that sorted names had to work around it.

## History

- **2026-11-04:** a character at a `U8` must be ASCII.
- **2026-11-05:** a `Str`'s `to_str` quotes it.
- **2026-11-11:** `Str.slice` was added.
- **2026-11-26:** `Str.slice` was removed.

## Related

- [Numbers](numbers.md): character literals as numerals, and the `U8`
  bytes of a string
- [Collections](collections.md): `List`, which `Str` wraps, and hashing
- [Methods](../forms/methods.md): structural `to_str` and deriving it by
  signature
- [Pattern matching](../forms/pattern-matching.md): string patterns as
  equality tests, and coverage
- [Effects](../forms/effects.md): the host streams, which carry bytes
