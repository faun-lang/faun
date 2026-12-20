# Strings

This note owns `Str`, Faun's text: what a string contains, how it is
written, spliced and compared, and where text and bytes are separated.
Character literals are numerals and belong to [numbers](numbers.md). This
note covers only how they relate to text.

## What a string is

- **`Str` is valid UTF-8**, stored as a `List(U8)` behind a private
  wrapper (`str.fn`). No other module can name the wrapper, so every `Str`
  came from a literal or from a method that kept it valid.
- **Bytes become text** through `Str.from_utf8`, which returns
  `Err(InvalidUtf8)` for ill-formed input, or `Str.from_ascii`. Text
  becomes bytes through `to_utf8`.
- **Matching and splitting compare bytes.** That is sound for text: no
  byte that continues a character equals one that begins a character, so a
  match never starts inside one.
- **`Str` has no positional indexing or slicing.** `len` counts bytes, and
  `pad_start` and `pad_end` count Unicode scalars.
- **`cmp` is byte order.** The first differing byte decides, and a string
  comes before every string that extends it. On UTF-8 that is Unicode
  scalar order. It is not a collation, so `"Zebra" < "apple"` and
  `"10" < "9"`.
- **A string in a pattern** is an equality test. It never covers a type,
  so clauses over strings end in a catch-all.

## Splices and `inspect`

A splice inserts text. `${value}` in a literal inserts a `Str` as it is,
and any other value as its `inspect()`, the value written as Faun source
writes it. A value whose type has no `inspect` cannot be spliced. `\$`
escapes a `${`. `pad_end` and `pad_start` pad text to a width, and
`"${value}"` is any value's text, so `"${count}".pad_start(7)` pads a
number as a splice writes it.

A splice ends at its first `}`. It may contain any expression written
without a `"`, a `{`, a `}` or a comment: a name, arithmetic, a method
chain, a call, a lambda. A value that needs a string or a record is bound
on the line above and spliced by name.

`inspect` writes source text, so a `Str`'s `inspect` is a literal, in
double quotes with its escapes: `"a".inspect()` is `"\"a\""`,
`3.inspect()` is `"3"`, `Email("a")` is `Email("a")` and `["a", "b"]` is
`["a", "b"]`. A string among a list's elements, a tuple's members or a
tag's fields reads as one string: a list of `"a"` and `"b, c"` splices as
`["a", "b, c"]`. The rule holds through generic code: `wrap(x) -> "<${x}>"`
gives `<a>` for `"a"` and `<3>` for `3`.

A type whose text has a format of its own names it for the format, beside
`inspect`: `Timestamp.to_rfc3339`, `F64.to_fixed`, and in the example
libraries `Date.to_iso8601` and `Position.to_fen`. A splice of such a value
calls it: `"${at.to_rfc3339()}"`.

## Text and bytes

Where data may not be text, it stays `List(U8)`. The host's streams read
and write bytes. `read_to_str!` is the one read that validates, with
`InvalidUtf8` among its errors. The `run_stdin!` runner passes a program
its input as `List(U8)`, so a program that hashes or decodes it pays for no
check, and one that needs text calls `Str.from_utf8`.

A character literal is a numeral, its scalar value. At a `U8` it must be
ASCII, below 128, so `'a'` equals the byte in `"a"`. Any other character is
more than one byte in UTF-8, so it is rejected there. At `Nat`, `Int` and
the wider words it is its scalar value: `'é'` at a `U32` is 233.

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

### Why do splices use `inspect`?

`inspect` is already how every value is written, so a splice adds no
second protocol. Faun has no traits. A splice is a method call, resolved by
the value's type as any call is, and generic code that splices requires
`inspect` through an ordinary `where` bound. Records, tuples and tag rows
have it structurally, so `"${result}"` works for an `Ok(48)` or an
`Err(Malformed)` with nothing declared.

The cost is one source form per type. There is no second form for
debugging, like Rust's `{:?}`, and no format language. Number formatting
and padding are method calls inside the splice, `${x.to_fixed(2)}`,
`${name.pad_end(12)}`.

### Why is the method `inspect` and not `to_str`?

A method `t.to_t()` returns its receiver unchanged, as `to_nat` on a `Nat`
does, so a generic bound on `to_t` means the same thing for every type. A
`to_str` that quoted a `Str` broke that, and the method that writes a value
as source is not a conversion. Roc and Gleam call the same method
`inspect`.

### Why does a `Str`'s `inspect` quote it, when its splice does not?

A value inside another is written by its own `inspect`, and a bare string
there cannot be distinguished from the text around it: `["a", "b, c"]` and
`["a", "b", "c"]` both printed `[a, b, c]`, and `Ok("")` printed `Ok()`.
With one source form per type, a string's is the one that reads back as
that string, as Rust's `Debug`, Python's `repr`, and the `inspect` of Roc
and Gleam give. Every language with one method for a value's text quotes
strings in it. A splice inserts text, and the text of a `Str` is itself.

The cost is that `${x}` and `x.inspect()` differ for a `Str`, and only for
a `Str`. A definition that writes its own text chooses: a splice for a
part shown as text, `"${degrees}°C"`, and `inspect` for one shown as a
value. A `Str`'s `inspect` also walks its bytes and builds a new string.

### Why not a second member for a value shown inside another?

Rust has `Debug` beside `Display`. In Faun every type with `inspect` would
need the second member too, and generic containers a bound on it: a second
protocol for the sake of one type. Quoting only in the `inspect` the
compiler derives for records, tuples and tags is not enough either. `List`
and `Result` are written in Faun and cannot test whether an element is a
`Str`, so a list of strings would stay ambiguous. A type whose text has a
format of its own, such as a date's ISO 8601, writes it in a method named
for the format.

### Why can a splice not contain a string?

So that a string is one regular expression, and every token is regular. A
splice that could contain a string made a string nest without bound, so
nothing short of the lexer could say where a string ended, or whether a
`#` or a `"` after it was code. An editor's highlighter, a formatter and a
search all had to carry a stack. Now a splice ends at its first `}`, and
the lexer keeps no stack for strings.

The cost is a binding on the line above wherever a splice called for a
string or a record: `route = names.join(" -> ")`, then `"${route}"`. Of the
679 splices in this repository when the rule was made, 30 needed one. A
line that had no block to bind in gets one, which is two more lines. A
string nested in itself, `"<${"<${n}>"}>"`, can no longer be written at
all.

### Why not only a name in a splice?

Rust's inline format arguments allow a name and nothing else, which makes
a splice trivial to read. Of the same 679 splices, 362 contain more than a
name or a dotted chain: arithmetic, a method call, a value padded in
place. Binding each would cost a line for more than half of them.

### Why does a splice take no width?

A width, `${value:<12}`, was a second language inside the first: its own
`:`, its own `<` and `>`, and a numeral that could be nothing else. It
wrote what `pad_end` and `pad_start` write, so it saved only their names.
Without it a splice holds one expression, as everywhere else, and a width
the program computes, `${name.pad_end(widest)}`, needs no new form.

The cost is length where a value other than a `Str` is padded:
`${wins:>7}` becomes `"${wins}".pad_start(7)`, or a helper that a table
names once.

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
- **2026-12-08:** a splice contains no string, brace or comment.
- **2026-11-11:** `Str.slice` was added.
- **2026-11-26:** `Str.slice` was removed.
- **2026-12-18:** `to_str` was renamed `inspect`, and a splice was stated as
  one rule: it inserts a `Str` as it is and any other value as its
  `inspect()`. A method `t.to_t()` returns its receiver unchanged, which a
  quoting `to_str` did not; Roc and Gleam name the method `inspect`, and
  every language with one method for a value's text quotes strings in it.
- **2026-12-20:** a splice stopped taking a width. `${value:<12}` is
  `"${value}".pad_end(12)`, and `${value:>7}` is `"${value}".pad_start(7)`.

## Related

- [Numbers](numbers.md): character literals as numerals, and the `U8`
  bytes of a string
- [Collections](collections.md): `List`, which `Str` wraps, and hashing
- [Methods](../forms/methods.md): structural `inspect` and deriving it by
  signature
- [Pattern matching](../forms/pattern-matching.md): string patterns as
  equality tests, and coverage
- [Effects](../forms/effects.md): the host streams, which carry bytes
