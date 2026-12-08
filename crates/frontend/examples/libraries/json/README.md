# JSON

Parse JSON text into a `Json` tree, render a tree as text, and decode a
tree into your own types or build one from them.

The API and its `expect` examples are in [`src/`](src).
[`examples/basic.fn`](examples/basic.fn) shows a record codec, a tagged
union, a record that contains other codecs, maps, `null`, and the round
trip that checks a codec.

## Decisions

- **Nothing is derived.** A codec is written out, one line for each
  member. It states every wire name, default and kind, so renaming a
  field in Faun does not change the format. A type's own decoder is found
  by its type through a `where` bound, as `to_str` is, so codecs compose
  and the library blesses no protocol.
- **A codec is checked by a round trip.** A codec names each wire key
  twice, once in each direction, and nothing checks that the two agree.
  An `expect` that encodes a value and decodes it again catches a key
  misspelled in one direction.
- **An object's fields are bound once, and decoders are called, not
  stored.** A Faun function is passed and called but never kept in a
  value, so decoders are not values to combine as Elm's are. Each read
  scans the members for its name and returns at once. The names that were
  read travel with the result, which is how the strict finish knows which
  members nothing read.
- **Each member says what its absence means:** an error, a default, or an
  explicit missing value.
- **Unknown and repeated members are errors by default.** A loose finish
  accepts them and reads the first of a name written twice.
- **A decode error says where it failed,** as a path of field names and
  array indices.
- **The grammar is RFC 8259's exactly,** so `[1,]` and `01` are rejected.
  A parse error gives the line and column where parsing stopped.
- **Integers keep every digit.** A number without a fraction or an
  exponent is an `Int`, which is arbitrary precision. An identifier
  larger than 2^53 survives a round trip, where JavaScript and many
  libraries round it. A number with a fraction or an exponent is the
  nearest `F64`.
- **A float that is not finite is written `null`,** since it has no JSON
  spelling.

## Performance

[`bench/`](bench) times parsing, and decoding with writing back, against
serde_json, Node and Python on the same input:

```sh
python3 bench/run.py --cpu 3
```
