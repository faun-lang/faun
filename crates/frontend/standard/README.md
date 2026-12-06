# Primary frontend standard library

`prelude.fn` exports `Bool`, `Order`, `Nat`,
`Int`, `U8`, `U16`, `U32`, `U64`, `F32`, `F64`, `List`, `Result`, `Str`,
`Hasher`, `Map`, `Mixer`, `Set`, `SortedMap` and `SortedSet` from sibling
modules, and four bounds from `bounds.fn`, named for the members a type
derives: `Equatable(a)` asks `a.equals : (a, a) -> Bool`, `Ordered(a)`
asks `a.cmp : (a, a) -> Order`, `Printable(a)` asks `a.to_str : a -> Str`,
and `Hashable(a)` asks `equals` and `hash_into` into the standard `Mixer`,
what a `Map`'s key or a `Set`'s member needs. A signature writes
`where Ordered(k)`, and the library's own signatures do.

`prelude.fn` chooses what every module sees without an import.
`standard.fn` is the package's public API: the prelude's names, and the
modules it exports, which a program imports by path. `combinatorics.fn` has
permutations, combinations and Cartesian products of lists:
`import std.combinatorics {combinations2}`.

A numeral takes its type from its position, as in Ori, and may be only a
`Nat`, `Int`, `U8`, `U16`, `U32` or `U64`; nothing else is made numeric by the
methods it defines. A numeral at a word is what the word's `from_nat` answers
for the number, worked out where it is compiled: `300` is not a `U8`, as
`U8.from_nat(300)` is `Err(TooBig)`, though `U8.wrap(300)` is 44. Call
`U8.from_nat` to check the fit of a number worked out at run time. A numeral nothing types is a `Nat`, or an `Int`
when it is negated. A character literal is its scalar value, and at a `U8`
must be ASCII: `'é'` is two bytes in UTF-8, so it is no `U8`, and is
refused with its bytes shown. The words are rings: they wrap by definition, and `sub`
is the ring's, not monus.

A numeral with a point, `1.5` or `1.0e-12`, is a float's, and only a float's:
`F32` or `F64` as its position decides, and `F64` where nothing does, built
through the float's `of_decimal(digits, scale)`, `digits / 10^scale`, and
negated through its `neg`. A numeral without one is never a float, so `3` is
not an `F64`; `3.0` is.

`F32` and `F64` are Ori's IEEE 754 binary32 and binary64 under `float/`,
ported whole: one core in `format.fn` that takes its format as a record, over
`U32` and `U64` patterns, computing each result exactly on naturals and
rounding it once, to nearest with ties to even. Every operation is total: an
invalid one answers the one NaN, and overflow an infinity. There are the
basic operations and `fma`, `sqrt`, the roundings to integers, conversions,
`to_str` and `from_str` that round-trip, `to_fixed`, `to_exponent` and
`to_precision`. `cmp` is the standard's total order, and `equals` follows it:
a NaN equals itself and `-0.0` is not `0.0`; `partial_cmp` and
`numeric_equals` are the hardware's. Ori's contract for them, rule by rule,
is `crates/frontend/examples/floats/`.

Their `add`, `sub`, `mul`, `div` and `sqrt` are recognized by their code:
nothing an equation says makes a definition IEEE 754's addition, so Barb
knows these five, at each float's own type, by a fingerprint of their code
and everything it calls, in a table `just bless` writes from this
directory. Editing them means blessing that table again. The definitions
stay, and answer wherever nothing faster does: on a target without float
instructions, and in a program that walks every body to check them, as
`crates/frontend/examples/floats/` is asked both ways. Folding answers a recognized call
from its operands with the host's own arithmetic, and x86-64
with one SSE2 instruction; a NaN may then be any NaN's pattern, which no
program can tell, since `to_bits`, `cmp` and `sign_bit` read every NaN as
one. `of_nat` of a natural below `2^52`, or `2^23`, is a recognized
subtraction: that power taken from the pattern of the power plus the
natural, both exact. What is left in software -- `of_decimal`, the other
conversions and the text -- costs a program that runs it thousands of
instructions an operation, and constant folding what it can a hundred
thousand steps of its budget: a numeral is folded, but slowly.

The words' `and`, `or` and `xor` reduce their answer modulo the word's
size. Two words' bits make a word, so the remainder changes nothing; it is
what shows range analysis the answer is one, since `Nat`'s bitwise walk is
recognized as nothing, and so what lets a `U64`, and an `F64` over it, be
held in a machine word rather than as a natural of any size.

`Nat.from_str` and `Int.from_str` read decimal text, `Err(Malformed)` where it
is not one: digits only, and for an `Int` a leading `-`. Every number type
has `min` and `max`. `Nat` has `gcd`, the greatest common divisor, nought
only for `Nat.gcd(0, 0)`; two integers' is `Nat.gcd(a.abs(), b.abs())`.
`U8` has the ASCII tests `is_digit`, `is_ascii_lower`,
`is_ascii_upper` and `is_ascii_letter`, and `to_ascii_lower` and
`to_ascii_upper`.

`Str` is UTF-8 bytes behind a private wrapper, with `len`, `concat`, `cmp` in
byte order and `equals` from it, `from_ascii`, `from_utf8` and `to_utf8`,
and `Str.hex(bytes)`, the bytes as lowercase hexadecimal, as a digest is
shown.
`Bool`, the integers and `Str` say themselves with `to_str`, a `Str` as a
literal writes it, quoted and escaped: `"a\tb".to_str()` is `"\"a\\tb\""`.
A splice `${value}` in a string is its value's text, a `Str` as it is and
anything else its `to_str`, decided once its type is known, the pieces
joined with `concat`. A width pads that text with spaces: `${value:<12}` is
its `pad_end(12)` and `${value:>7}` its `pad_start(7)`. The
width is a numeral, counted in Unicode scalars, and text already that wide
is left whole. A string or character literal writes `\n`, `\r`, `\t`, `\0`,
`\\`, `\"`, `\'` and `\$` for themselves, and `\u{...}` for any scalar by
its one to six hexadecimal digits, as Rust does. For reading text there are `is_empty`, `split` at a separator,
`lines` at `\n` or `\r\n`, `trim` of ASCII white space, `starts_with`,
`ends_with`, `drop_prefix` and `drop_suffix`; for writing it,
`pieces.join(separator)`, `repeat`, `pad_start` and `pad_end`. There is no
positional indexing or slicing on `Str`. For a format that specifies byte
offsets, use `to_utf8`, work on the byte list, and check any new text with
`Str.from_utf8`. A numeral pattern of a word and a string pattern are each
a test of equality, asked before the clause's guard.

Each public method of the library's exported types has examples,
`expect`s written directly beneath it, which are its
[examples](../../../notes/forms/modules.md#examples): read there, they show
it used, and `just test-std` asks them with the library's other
expectations. Two kinds have none: `hash_into`, which only a hasher calls,
and a member written as a signature alone, `cmp`, `equals` or `to_str`,
whose body the compiler derives, which an `expect` cannot stand beneath.

`List` follows Ori's standard list: `len`, `is_empty`, `append`, `concat`,
`prepend`, `map`, `map2`, `flat_map`, `flatten`, `join`, `filter`, `count`,
`any`, `all`, `fold`, `fold_until`, `try_fold`, `fold_right`, `trail`, `reverse`, `first`, `last`,
`get`, `put`, `set`, `update`, `exchange`, `try_map`, `find`, `find_index`,
`partition_point`, `equals`,
`contains`, `sum`, `take`, `drop`, `take_while`, `drop_while`, `split_at`,
`partition`, `zip`, `unzip`, `cross`, `enumerate`, `windows`, `min`, `max`,
`sort`, `sort_on` and `to_str`, and the constructors `List.range(n)` and
`List.repeat(x, n)`. `sort` is a stable merge sort by the element's `cmp`, and
`sort_on` by a key's. `fold_until` is a fold whose step answers `Continue(state)` to go on or
`Stop(state)` to answer at once, and `try_fold` one whose step answers a
`Result`, stopping at the first `Err`: with recursion, they are how a walk
leaves early, there being no loops. `put` writes an element and leaves a list with none
at that index unchanged; `set` answers `Err(OutOfBounds)` there instead.
`update(index, change)` replaces the element at an index with `change`
applied to it, in `Map.update`'s order, and like `put` leaves a list with
none there unchanged: `counts.update(i, |n| n + 1)`.
`join` puts a separator between the pieces of
anything with `empty` and `concat`: `["a", "b"].join(", ")` is `"a, b"`,
and `[[1], [2]].join([0])` is `[1, 0, 2]`. `to_str` writes a list as it is written, `[1, 2, 3]`. A list
pattern's rest may go unnamed, as `[a, b, *]`. A
lookup that can miss answers a structural tag: `Err(OutOfBounds)`,
`Err(Empty)` or `Err(NotFound)`. Nothing is recognized by name: `len` is
answered from the length a list holds because Barb recognizes what it
computes.

## Tags

Tags follow Ori (`notes/values/tags.md` there). A capitalised word no visible
declaration claims is a structural tag: it belongs to no module and needs no
import, and rows of tags join by unification where values meet, so
`[NotFound, SomethingElse]` and `[Blah, NotFound]` flow into one
`[Blah, NotFound, SomethingElse]`. A row written in a signature is closed for
the body, which may answer only those tags, and open to callers, which may
join it with their own. A closed row a body answers where its signature's
row stands is rebuilt in that row, however the body came by it: bound by a
pattern, answered by a call such as `results.get(0).ok_or(Err(Gone))`, or read
from a field. A row in a parameter is what a definition handles
and stays closed. Clauses, or an `is`'s arms, that take a row apart with no
catch-all close it, so a caller cannot hand them a tag nothing matches. A closed row answered
where a wider one is still being worked out joins it, as in Ori: a definition
answering `Bad(message)` in one clause and another's closed
`[Absent, Found(Nat)]` in the next answers all three, the closed value
rebuilt in the wider row where it is answered.

A word some visible declaration also claims is read as its position's type
decides: a tag row takes the tag, a nominal type its constructor, and a
position nothing decides the one declared reading, or an ambiguity error
where several types declare the word. `Type.Ctor` names a constructor
outright, in expressions and patterns. Inside a type's block, a bare word the
type declares means its own constructor. `export {T}` keeps `T`'s
constructors private, and a same-spelled structural tag never becomes one.
`export {T.*}` makes them public, and an importer may then select one by
itself, as Ori does: `import std.host {Read}` binds that constructor alone.

A sum's own name is a constructor standing for all of its constructors, as
in Ori. Among a clause's parameters, `Bot(bot)` matches whichever constructor
holds the value and binds its payload, and `Bot(next)` in that clause's guard
or body builds the constructor it matched. The clause is resolved once for
each constructor, in declaration order, so each copy's payload has one
concrete type. Every constructor must carry as many fields as the clause
names, and a clause names the sum this way once. Elsewhere, whether in a
binding, a lambda, or a clause that took nothing apart this way, the spelling
is refused. A word that also names a constructor in scope means that
constructor, and so does a wrapper's own name. A type exported without `.*`
does not stand for its constructors in modules that import it.

Faun specializes from the types checking recorded rather than inferring each
specialization again, so where a closed row is answered as a signature's
wider one, a caller's, the value is rebuilt in the wider row. Unlike Ori's,
a tag row may write `*`, `[A, *]`, a rest its caller chooses, as a record
does. A constructor may be passed as a callback,
`[1, 2].map(Found)`, as any function may.

A closed row has `equals` and `to_str` without declaring them, as in Ori:
two values are equal where they are one tag with equal fields, and a tag is
written as its name, and its fields after it by their own `to_str`,
`Invalid(3)`. A row a caller may still add tags to has neither. `Result`
asks for its `equals` by its signature alone, both sides by their types'
own, so `Nat.from_str(text) == Ok(48)` asks it of a `Nat` and a row.

A closed record and a tuple have `equals`, `to_str` and `hash_into` the same
way, and a tuple `cmp` too. A record is written with its fields in the order
of their names, `{x: 1, y: 2}` however it was written, and a tuple with its
members in order, `(1, "a")`. A record with `*` has none of them: its other
fields are a caller's.

`value?` is an `Ok`'s value, or its `Err` answered at once by the clause or
lambda it is written in, which answers a `Result`. Each `?` adds its
producer's failure tags to that answer's row, so failures from several
producers join without an umbrella type, and a signature's row admits only
its own.

A signature may write `_` for any part of a type it leaves to the clauses:
`app : {stdin: List(U8), *} -> Result(Nat, _)` holds what it writes, and its
failure row is whatever its `?`s join, reported by the row's own `to_str`.
Such a definition is worked out as an unsigned one is, from the type written
rather than from nothing, so it takes no `where` bounds. `_` stands for a
type nowhere else: a data declaration or an alias says its type in full.

```sh
cargo run -- check crates/frontend/examples/utilities.fn
cargo run -- emit --target x86_64-linux barb crates/frontend/examples/main.fn
```

A key says what it is made of through `hash_into : (T, h) -> h`, generic over
any hasher: `Hasher(h)` is the alias for a type with `write_u64` and
`write_bytes`, and nothing more, so a key can feed a hasher but never read a
digest out. The numbers, `Bool`, `Str` and `List` define it; a tuple has its own,
feeding its members in order, and a closed record its own, feeding its fields
in one order fixed by its type. `Map` and `Set`
feed the library's own `Mixer` (`mixer.fn`) and keep their entries in
insertion order, so no program observes the mixing. The package exports
`Mixer` as a type alone, for a generic signature over a map to bound its
key by `k.hash_into : (k, Mixer) -> Mixer`; neither its seed nor its digest
is exported. `SortedMap` and `SortedSet` are AVL trees ordered by the key's
`cmp`, for keys that must come back in order. A container is built from a
list by the container, so the caller says which: `Map.of_list(entries)`,
`Map.grouped(values, key)` gathering values by a key, and
`Map.counted(values)` counting how many times each occurs, as Python's
`Counter` does, `Map.counted(["a", "b", "a"]).get("a").ok_or(0)` being 2.
`SortedMap` has the same three, its keys in order, and both sorted
containers answer the part of themselves from a key on, `from(low)`, or
between two, `range(low, high)`, `high` itself left out, walking only the
parts of the tree holding them, as Rust's `BTreeSet::range` does.
`words.from(prefix).take_while(|w| w.starts_with(prefix))` is every word
with that prefix. Both update a key as
Python's `defaultdict` does with `update_or(key, missing, change)`, which
changes the value there, or `missing` where the key is absent, so a key
first met answers `change(missing)`: `counts =
counts.update_or(word, 0, |count| count + 1)`. Two containers are equal
where they hold the same entries, however each was built. A container's
`to_str` writes the call building it, its entries in `to_list`'s order:
`Map.of_list([("a", 1)])`, `SortedSet.of_list([1, 3])`.

A type's block asks for `equals`, `cmp`, `to_str` or `hash_into` by writing
its signature with no clauses, as in Ori, and has the structural member of
what the type holds. A sum's values are equal where they are one constructor
with equal fields, ordered by which constructor the type declares first and
then by their fields in turn, written as a tag is, `Filled(1, x)`, and fed to
a hasher as the constructor's place among several, `write_u64`, then each
field. A wrapper's are what it wraps: `Point : {x: Nat, y: Nat}` is equal
where its records are and written as its record is, `{x: 1, y: 2}`, and has
no `cmp`, since a record has none. A field whose type is a variable is asked
through a `where` bound the signature writes, as it would for a written body:
`equals : (Slot(k, v), Slot(k, v)) -> Bool` with `k.equals` and `v.equals`
is `Map`'s `Slot`'s. A signature other than `(T, T) -> Bool`,
`(T, T) -> Order`, `T -> Str` or `(T, h) -> h` over its own type is refused.

A type with `cmp`, written or asked for, has `equals` from it, `Eq` and
nothing else, with `cmp`'s bounds, so the two cannot disagree; it declares
no `equals` of its own, and one that does is refused. Barb answers
`cmp(a, b).eq()` of the numbers as the one comparison `equals` was.

Generic code that uses a method has a `where` bound, as in Ori: structural,
met by any type having the member, with no trait and no runtime dictionary.
A signature writes them after `where`, parted by commas, often a member to a line:
`sum : List(a) -> a where` over `a.zero : a` and `a.add : (a, a) -> a`, a
value member named on the type as `a.zero`; an unsigned definition
infers them. In `double(x) -> x.mul(2)`, the shared shape of `mul` lets
`2` take the type of `x`. The function requires both `mul` and a type that
accepts that integer literal. Only `Nat`, `Int`, `U8`, `U16`, `U32` and
`U64` accept integer literals. For `Int` and the word types, the compiler
evaluates `from_nat` at compile time. Each specialization calls the concrete
type's own `mul`.
A bound may mention a variable the signature does not, and another bound may be
on it: in `r.fold : (r, Nat, (Nat, x) -> Nat) -> Nat` with `x.name : x -> Str`, `x`
is whatever `r`'s `fold` hands over, which `r`'s implementation says at each
specialization. A bound on a variable neither the signature nor such a bound
reaches is refused, and one whose types no implementation determines is refused
where it is used rather than guessed.

A field read an unsigned definition makes off a value it takes generically,
`x_of(v) -> v.x`, is such a bound too, met by anything having the field: a
record, whatever else it holds, or a declared type whose record has it, at
that type's arguments. A read with no call is the field where a type has a
field and a method of one name, and a method taking nothing else where it
has only the method. Reading is all it opens: an update, `{x: 1, *v}`, asks
for a record, since it would build a declared type without its constructor,
and a signature writing a record, `{x: Nat, *}`, asks for a record too, having
no way yet to ask for a field alone.

`Name(a) = where ...` names requirements that a `where` clause applies
together as `Name(a)`. An alias is no type and has no implementation: it
expands where it is applied, and composes, exports and imports as a type name
does. A variable its body names besides its parameters is its own, apart from
the clause's; a member required twice alike is required once, and twice
differently is refused, as is an alias that applies itself.

`Name(a) = type` names a type of its parameters: `Edge(w) = {target: Nat,
weight: w}` makes `Edge(Nat)` the record `{target: Nat, weight: Nat}`, and
nothing downstream sees `Edge`. A use gives it as many types as it has
parameters. Its type names no variable but its parameters, and every one of
them, since an alias is the type it names and could not tell `Id(Str)` from
`Id(Bool)` by one it leaves out; a type that keeps such types apart is
declared with `:`. No alias names itself, directly or through another.

Records are structural and unordered. `{name: Str, *}` is a record with at
least a `name`, and reading `.name` asks exactly that of whatever record it
is given. On a receiver nothing has typed yet, `.name` without parentheses is
such a read, as in Ori, and never a guess at a method of that name; `{x, *}` in a pattern names some fields and takes the rest;
`{x: e, *r}` is `r` with `x` replaced, and adds or retypes nothing. A tuple
A record literal handed alone to a function whose signature pairs two values of
one shape, `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)`, is that function
applied a field at a time, as Ori's record builders are: `both({x: rx, y: ry,
z: rz})` pairs `rx` and `ry` into `{x, y}`, then that with `rz` into the whole
record, each field evaluated once in the order written. The signature's shape
asks for it, never the function's name.

`(a, b)` is a positional product of two or more, built by its literal and
taken apart by a pattern, and never unifies with a record. A binding may
take a record or tuple apart, since that always matches, and a type's one
constructor. A closed record and a
tuple have `equals` without declaring it, as a tag row does, each component
equal by its own type's `equals`, and a tuple has `cmp`, its positions in
order with `Order.or`;
a record has no order of its fields, and an open record no `equals`, its other
fields being a caller's. A declared type writes its own, or asks for the
structural one by its signature alone.

`&`, `|` and `^` are `and`, `or` and `xor`, as in Ori: logical on `Bool` and
bitwise on `Nat` and the words, and looser than a comparison, so
`x == 3 & y == 5` needs no parentheses and `(a & b) == 8` does. `!` is
`not`: logical on `Bool` and every bit flipped on the words, so
`b & c | !b & d` reads as it would in C. The words also have `zero`, and
`shift_left`, `shift_right`, `rotate_left` and
`rotate_right`, each by a `Nat` count of bits; a shift by the width or more
is nought. They count their bits with `count_ones`, `trailing_zeros` and
`leading_zeros`, each a `Nat`; nought has the width of trailing and of
leading zeros, so `word.trailing_zeros()` is the index of the lowest set
bit wherever there is one. `count_zeros`, `leading_ones` and
`trailing_ones` count the complement's, as Rust's integers do. Each is
plain arithmetic, and a target with an instruction for a count answers
it with that. `Nat` has `shift_left` and `shift_right` too, which lose no bits
going up, so `inst.shift_right(10) & 7` takes a field out of an encoded
instruction. Where the number fits a machine word, a shift by a known count
is one shift instruction, and a mask of low bits, `& 7`, is read as the
width it keeps, as `% 8` is, which costs nothing where the value is no wider. `Int` has no bitwise operations.

`Nat`, `Int` and the words define `+`, `-`, `*`, `/`, and `%`, and the floats
all but `%`. A type is ordered by
defining one `cmp : (T, T) -> Order`, and `<`, `<=`, `>` and `>=` are fixed views of
its `Order`, as `equals` is, so they cannot disagree; `Bool` and every number type define it. Natural subtraction is
monus. Signed division is Euclidean, as Ori's is: the remainder is never negative,
so `-7 / 3` is `-3` and `-7 % 3` is `2`. For every integer type, division by zero returns zero and `a % 0` returns `a`;
a float's division by zero answers an infinity, or NaN for `0.0 / 0.0`, as above.
`U8` arithmetic uses unsigned representatives and wraps modulo 256; in particular,
`0 - 1` is 255 rather than natural zero.

The structural empty variant type `[]` is the uninhabited result used by
applications; it needs no blessed standard-library name. `Never` remains an
ordinary available constructor spelling. Each target has its own host module,
`hosts/<target>.fn`, mounted at `std.host`, and what every target shares is
`hosts/common.fn`, which each imports as `hosts.common`: the rows, `Mode`,
and the walks that go on until a stream is done. What a host module keeps
for itself is its target's: its descriptors, its flags and its error
numbers. Each declares Ori's host streams, but for Apple Silicon macOS's,
a baseline that does not import `hosts.common` and offers only `args`,
`exit!`, `stdout`, and a `print!` and `write!` that answer `{}`:

```
Host : {args: List(Str)}.(
  exit! : (Host, U8) -> []
  stdin : Host -> Stdin
  stdout : Host -> Stdout
  stderr : Host -> Stderr
  files : Host -> Files
  entropy : Host -> Entropy      # x86-64 Linux and WASI
  monotonic : Host -> Monotonic  # x86-64 Linux and WASI
  listen : Host -> Listen        # x86-64 Linux
  open_poller! : Host -> Result(Poller(c), PollError)   # x86-64 Linux
)

Stdin    read! : (Stdin, Nat) -> Result(Chunk, ReadError)
         read_to_end! : Stdin -> Result(List(U8), ReadError)
         read_to_str! : Stdin -> Result(Str, [IsADirectory, Other(Nat), InvalidUtf8])
         lines! : Stdin -> Result(List(Str), [IsADirectory, Other(Nat), InvalidUtf8])
Stdout   write!, write_all! : (Stdout, List(U8)) -> Result(Nat, WriteError)
Stderr   write!, write_all! : (Stderr, List(U8)) -> Result(Nat, WriteError)
Files    open! : (Files, Str, Mode) -> Result(File, OpenError)
File     read!, read_to_end!, read_to_str!, lines!, write!, write_all!, as the streams
         close! : File -> Result({}, CloseError)
Entropy  bytes! : (Entropy, Nat) -> Result(List(U8), EntropyError)
Monotonic now! : Monotonic -> Instant
         sleep_until! : (Monotonic, Instant) -> {}
         sleep! : (Monotonic, Duration) -> {}
Instant  since : (Instant, Instant) -> Duration, and cmp
         plus, minus : (Instant, Duration) -> Instant, kept to what an Instant holds
Listen   bind! : (Listen, Address) -> Result(TcpListener, BindError)
TcpListener accept! : TcpListener -> Result(TcpStream, AcceptError); close!
TcpStream receive! : (TcpStream, Nat) -> Result(Chunk, ReceiveError)
         send!, send_all! : (TcpStream, List(U8)) -> Result(…, SendError); close!
Poller   add! : (Poller(c), Source(c)) -> Poller(c)
         wait! : Poller(c) -> [Fired(Poller(c), Event(c)), Empty(Poller(c))]; close!
Source   [Accept(TcpListener, c), Receive(TcpStream, Nat, Duration, c), Send(TcpStream, List(U8), Duration, c), After(Duration, c)]
Ip       [V4(U32), V6(U64, U64)], with parse, any and loopback; Address = {ip: Ip, port: U16}
Mode     [Read, Overwrite, Append, CreateNew, Edit, Load]
Chunk    = [Data(List(U8)), End]
```

A status is a `U8`, since a byte is all of one every target keeps, so a
status worked out from a `Nat` says how it is cut down, `U8.wrap(n)`,
rather than a target wrapping it or not as it happens to.

Each error is a row of tags of its own, holding only what that operation can
meet, and `?` joins them where they meet:

```
OpenError   [NotFound, Denied, AlreadyExists, NotADirectory, IsADirectory,
             Escapes, NoSpace, Unsupported, Other(Nat)]
ReadError   [IsADirectory, Other(Nat)]
WriteError  [BrokenPipe, NoSpace, Other(Nat)]
CloseError  [NoSpace, Other(Nat)]
EntropyError [EntropyUnavailable]
IoError     all of them, and NotEmpty, for a program's own signatures
```

each host reading its own error numbers into them, and keeping the number
in `Other` where no tag says it. The rows are structural, so a program
imports `IoError` and names the tags without importing them. A write to a
pipe nobody reads answers `BrokenPipe` on every target. The Linux target
ignores `SIGPIPE` before anything else runs in a program that writes, so the
write answers rather than the signal ending the program from inside it; a
runner that meets it finishes quietly with status one.

A `read!` moves some bytes, at most 64 KiB at once (1 KiB on sim65), or
answers `End` where the stream has ended; asked for none, it answers none
without asking the target. A `write!` moves some bytes and answers how many.
`read_to_end!` and `write_all!` are Faun, going on until the stream is done;
`write_all!` answers an error where a write takes none of what it is offered,
rather than asking again. `Entropy.bytes!` answers exactly as many
cryptographically secure bytes as asked, drawing from the operating system's
generator afresh each time (`getrandom` on Linux, `random_get` on WASI), or
`EntropyUnavailable` where it has none to give. sim65 and macOS have no `entropy`, so a program drawing is refused
there. `Monotonic.now!` answers the moment it is on the monotonic clock,
never earlier than one read before it; an `Instant` compares with another
and `later.since(earlier)` is how long passed, as a signed `Duration`, but
it holds no number a program can read or print, since where the clock
starts is the target's. `Duration`, in the standard library, is exact
nanoseconds as an `Int`, made and read in named units (`of_secs`,
`of_millis`, `of_micros`, `of_nanos`, `to_nanos`, and `to_secs` as an
`F64`), and prints in the largest unit it reaches, as `1.5s` or `250ms`. The `Host`, `Stdin`, `Stdout`,
`Stderr`, `Files`, `File` and `Entropy` constructors remain private, so only the target
makes one. A method of a value's own type is reached whether or not the type
was imported, so `host.stdout.write_all!(bytes)` needs only `Host`. A method a
type's block writes without a signature is one all the same, called with a dot
from anywhere its type reaches; its type is inferred before its callers'.

Every stream is what a descriptor names, the standard three first, held in
a private `Fd` as wide as the target's descriptors are (`U32`, and `U16` on
sim65), so no number a program worked out is handed a routine as one. A
target answers for four routines over descriptors: bytes written, bytes read,
a name opened, and a descriptor closed. Bytes cross where they lie: a write
hands the target the list's own bytes, and a read fills a new list the target
is handed room in, so nothing is copied on the way. Each answers a number, or an error as a kernel does, that
far short of the top of a word; the host module's `outcome` tells which, so
nothing is kept between one call and the next.

`Files.open!` finds a name beneath where the program runs and nowhere else: a
name reaching above it, by `..`, from the root or through a link, is refused as
`Escapes` where the target can tell, and as `Denied` under WASI. sim65 opens
whatever it is handed, so its host module refuses a name from the root or
holding a `..` itself, and cannot see a link. Linux opens each file so that
a program it starts is not handed it. A name holds no nought byte; where the kernel reads a
name up to one, the host module appends one, in place where the name's buffer
has room and nothing else holds it. How long a name may be is the target's to
say: Linux and a WASI host refuse one too long themselves, and sim65, which
would copy a longer one past its own 1024 bytes, is never handed one over
1023.

A `File` is a resource: whatever opens one must use it up exactly once on
every way it goes on, by closing it or answering it to something that does.
Dropping one, using one after it is closed, and leaving by `?` while one is
held are each refused where the program is checked. `?` closes nothing, so a
file is closed before `?` is asked of what reading or writing it answered:

```
source = files.open!("input.txt", Read)?
reading = source.read_to_end!()
closing = source.close!()
contents = reading?
closed = closing?
```

Nothing is written to say what a function does with a file it is handed:
one that only reads, writes, or hands it on to what does the same lends it,
and its caller still holds it; one that closes or answers it on every way it
goes on takes it. A function that does one on some ways and the other on
others is refused. What makes a type a resource is a routine the target
declares as using up what it is handed, here closing a descriptor; a type
holding a resource, such as `List(File)` or `Result(File, OpenError)`, holds one
too.

A record's fields holding a file are each held on their own: `pair.a.close!()`
uses up only `pair.a`, and `pair.b` is still to be used up, through its field or
by reading `pair` whole, which is refused once a file in it is used up. A field
holding no file, `pair.count`, is read whatever its record's files are. A
field read off a value no name holds, such as what a call answers, drops that
value's other files, which is refused.

A test or an arm whose pattern names the file takes the value apart, as `=`
does: where `opened is Ok(file)` holds, `file` holds the file and `opened` is
gone. Where it fails, `opened` is as it was. On either side, a value holds a
file only where some value it can still be holds one: where `opened is
Ok(file)` fails, `opened` is an `Err`, which holds none, and where
`files is []` holds, the list is empty. A row with a guard rules nothing out,
since the guard may fail, and neither does a number, a range or a string. A
pattern naming nothing that holds the file, `opened is Ok(_)`, only looks. Where an `&` fails after a test in it
held, what the test took apart is whole again, so the `else` has `opened` to
close.

A walk over files is a recursion like any other: a list of files is used
up an element at a time, each clause closing what it takes or handing it
on, and every file opened is closed once on every way the walk goes.

```
closed_all! : List(File) -> Nat
closed_all!([]) -> 0
closed_all!([file, *files]) -> (
  closed = file.close!()
  rest = closed_all!(files)
  rest + 1
)
```

`host.print!(text)` and `host.println!(text)` write a text to standard output,
the second with a line's end, and `host.print_lines!(lines)` each of a list
with a line's end after each; each answers `Result({}, WriteError)`.
`host.stdin.lines!()`, or a file's `lines!()`, reads every line to the end,
each without its ending, as `read_to_str!` then `lines` would. An effect whose
answer nothing needs is written on a line of its own, which binds it to `_`;
`host.println!(text)?` on a line of its own passes a failed write on.
Only an effect, a call of a name ending `!`, may stand so; anything else is
bound to a name:

```
main!(host) -> (
  host.println!("Hello, world!")
  host.exit!(0)
)
```

A line beginning with an infix operator, or with a `.`, goes on with the
line before rather than standing on its own, so a long condition may be
broken before its `&`. A `-` held to what follows it is a negation and
begins a line of its own.

## If

`if condition then yes else no` answers `yes` where the `Bool` condition is
`True` and `no` where it is `False`, working out only the branch it chooses;
both answer one type, a branch that never answers, of type `[]` as
`host.exit!(2)` is, taking the other's, and `else` is always written. It takes everything
after its `else`, so it begins an expression, as a clause's body, a
binding's value, an argument or a branch; as an operand it is written in
parentheses, `1 + (if late then 10 else 0)`. A line of a block beginning
`if` begins one, where after a clause it is that clause's guard.

A branch may leave its clause with `?`, as the clause's body may, whether
its value is the clause's answer or goes on into more of the body: the rest
of the body goes on from each branch that does not leave. A resource one
branch uses up the other uses up too, unless that one leaves.

On `Bool`, `&` and `|` likewise work out their right side only where the
left has not decided: `n == 0 | odd(n - 1)` stops at nought. That is
promised, and belongs to the operators: `a.or(b)` and `Bool.or(a, b)` are
ordinary calls, working out both before `or` is asked. For any other type, an operator's right side is worked out where
its definition reads it, which the optimizer arranges where it can and does
not promise: `Order.or` reads its second order only on a tie, so in
`a.cmp(b) | slow(x).cmp(slow(y))` the slow comparison runs only where the
first ties.

```
sign : Int -> Str
sign(n) -> if n < 0 then "negative" else if n == 0 then "zero" else "positive"
```

## Is

`value is pattern` answers whether the value has the pattern's shape: any
pattern a clause's parameter takes, with alternatives in parentheses, `x is
(A | B)`. What the pattern binds is seen where the test is known to have
held: along the rest of an `&` chain, in the `then` of an `if` whose
condition is the test or such a chain, in a clause's body from its guard,
and for the lines below an `else` line. Past an `|`, a name both sides bind is
seen, from whichever held, at one type; one only a side binds is not, and
neither is a name under `!` or in `else`. A use there says so.

```
doubled(r) -> if r is Ok(v) & v < 100 then v * 2 else 0
both(a, b) -> if (a, b) is (Ok(x), Ok(y)) & x <= y then y - x else 0
size(shape) -> if shape is Circle(n) | shape is Square(n) then n else 0
first_large(xs) if xs.first() is Ok(x) & x > 10 -> x
```

A guard's `|` is tried as an `|` among a clause's parameters is: where the
left holds and what follows it fails, the right is tried.

`is` binds tighter than `&` and looser than a comparison; a test tested
again, `x is A is B`, or compared, `x is 3 == y`, is refused. A name in a
test's pattern always binds, as `=` does, even one already in scope: `r is
Ok(limit)` binds `limit` again where it holds, and `Ok(==limit)` compares
with it instead. `?` on the right of `&` or `|` is refused, since that side may
not be worked out. A test of a value holding a file takes it apart as the
host's resources say. Not yet: a type taken apart by its own name, as
`U8(…)`.

## Wholes and comparisons in patterns

`name is pattern`, where a pattern stands, binds the whole value to `name`
and takes it apart with `pattern`. `==name` matches a value equal, by its
type's `equals`, to a name from outside the pattern, and binds nothing:
a constant, or in a test a name bound before it. It touches the name, so
`a ==b` is refused, as `a -b` is. Within one pattern, across a clause's
parameters too, two parts are asked equal by writing a name twice, `[a,
a, *_]`, and `[a, ==a]` is refused.

```
merge([x, *xs], right is [y, *_]) if x <= y -> [x, *merge(xs, right)]
found(r, node) -> r is Some(==node)
strip_prefix([byte, *rest], [byte, *prefix]) -> strip_prefix(rest, prefix)
```

`==name` asks its equality where the rest of the pattern has matched,
before a clause's written guard, and so stands in a clause's head or a
test, outside any `|`. It compares a part: a test's or an arm's whole
pattern is never one, the whole value being compared with `x == y`, or in
arms with a guard. A binding cannot fail, so neither form stands in a
binding's or a lambda's pattern. A value holding a resource is named whole
or taken apart, not both.

## Arms

`value is ( arms )` answers by the first arm, a line apiece, whose pattern
matches the value and whose guard, `if condition`, holds. What an arm's
pattern and its guard's tests bind is seen by its value alone. The arms
must cover every value, as a definition's clauses must, a guarded arm
covering nothing; every arm answers one type, an arm of type `[]` taking the
others'. So does a `return`'s value, against what its clause answers: a
path that never answers fits wherever paths meet, though nothing of another
type becomes a `[]`.

```
area(shape) -> shape is (
  Circle(r) then 3 * r * r
  Rect(w, h) then w * h
  Dot then 0
)
```

An arm takes every pattern a clause's parameter does, alternatives
unparenthesized, `Celsius(c) | Kelvin(c) then c`, and its value may be a
block. As an `if`'s branches, arms may leave by `?` or an `else` line.
Clauses suit a body that is the dispatch;
arms suit a value worked out partway through one.

An arm's pattern and guard are a condition, so as after an `if`'s, a
leave may stand where `then` would: `P return value`. A leaving arm adds nothing to the type the arms answer, and stands
where the `is` is a line's value or a body's answer, not inside an operand
or an argument. Arms on a line of their own go on with nothing, each that
does not leave answering `{}`:

```
counted([]) -> Ok(0)
counted([r, *results]) -> (
  r is (
    Err(Skipped) return counted(results)
    Err(error) return Err(error)
    Ok(_) then {}
  )
  count = counted(results)?
  Ok(count + 1)
)
```

## Leaving lines

A block's line `condition else …` goes on where the condition holds, the
lines after it seeing what it bound, and where it fails, leaves the clause
or lambda: `else return value`, the value any expression, a block doing
its steps first among them. A line `if condition return value` leaves where the
condition holds, what the condition bound seen by the `return` alone, and
goes on where it fails. The lines after either answer, and where there are
none the block answers `{}`.

```
first_over(xs, k) -> (
  if k == 0 return 0
  xs is [x, *_] else return 0
  x / k
)
```

An `else` line says what should hold, its names going on below; an `if`
line bails out on a case. `return` stands only in a leaving line, so every
way out of a body is one. A leaving line leaves from any block, its
clause's body, a branch, an arm, or a block whose value goes on into more
of the body. `expect` stands only at the top level, as a test; in a body it will
be an assumption checked in development, which is not built.

## Walks

There are no loops. A walk is a function calling itself, a fold, or a
list's own methods, and a call whose answer is its caller's is a jump, so a
walk of any length runs in constant stack. A walk leaves early by answering
instead of calling itself again, or by `fold_until`, whose step answers
`Continue(state)` or `Stop(state)`. Why is in `notes/iteration.md`.

```
summed : (List(Nat), Nat) -> Nat
summed([], total) -> total
summed([x, *xs], total) if x > 100 -> summed(xs, total)
summed([x, *xs], total) -> summed(xs, total + x)
```

## Or-patterns

`A | B` among a clause's parameters matches either alternative, and every
alternative binds the same names at the same types. A clause holding one is
a row for each choice of alternatives, checked and covered as those rows
would be. A binding's or a lambda's pattern must match whatever it is
handed, and holds none: names, records, tuples, and the constructor of a
type that has no other, as in `(value, Memo(entries)) = step(n)`. A
binding's or a lambda's pattern binds each name once.

## Binding again

`=` binds a name on the lines below, to the end of the block it stands in,
whether or not it was bound before: a name bound again shadows the one
before it there, at any type, `x = Nat.from_str(x)?` after `x =
text.trim()`, and the one before is seen again after the block. A branch's,
an arm's and a lambda's bindings are their own, so none is seen after it.
`count = count + 1` is a step, and `(a, b) = (b, a)` swaps. A binding that
binds a name again, and that nothing reads, is refused: a branch's
binding is gone after the branch, so what a branch decides is bound where
the branch is, `x = if c then a else x`. A block whose last line is a
binding or a leaving line answers `{}`. Nothing changes in place: a method
answers a new value, so a step is written whole, `order =
order.append(node)`, and a list nothing else holds is still written where
it lies. Values have no identity, so `snapshot = order` stays what it was
when `order` is bound again.

```
bumped(up, n) -> (
  (count, label) = if up then (n + 10, "up") else (n, "down")
  (count, label)
)
```

A test's or an arm's pattern binds a name in scope again as `=` does,
where it matched: `r is Ok(limit) else return 0` binds `limit` for the
lines below. A name in a pattern always binds; `==limit` compares. A
lambda's parameters are its own, shadowing names around it within the
lambda, and so are a test's names there. `=` binds no name of the body in a
condition, or on the right of `&` or `|`, where it may not be worked out.

A clause's head, or a test's pattern, may bind a name twice, and then
matches only where both are equal by their type's `equals`: `doubled([a, a]) -> True` is
`doubled([a, b]) if a == b -> True`, the equality asked before any guard
written. The clause covers only equal values, so another must cover the
rest, and an alternative of `|` binds each name once, since the equality is
asked of the whole clause.

```
bucket : Nat -> Nat
bucket(0) -> 0
bucket(1 | 2) -> 1
bucket(_) -> 2
```

## Ranges

A range pattern, `lo..hi` of numerals or characters, is inclusive at both
ends and follows Ori (`notes/forms/pattern-matching.md` there). Either end
may be negative, `-10..-1`, or `_`, leaving that side open: `_..-1` and
`0x80.._`; `_.._` is refused as the wildcard it would be. A range binds
nothing, and is a test of the value's `cmp` at each end it has, asked with the
clause's other literal tests before its guard. A clause holding one is
guarded, so it covers nothing, and a group of them ends in a clause without.
A reversed range, which could match nothing, is refused. Unlike Ori's, a
range may stand in an or-pattern's alternative, since each alternative is a
row of its own, as a word's numeral already may.

```
utf8([0xe0 0xa0..0xbf 0x80..0xbf *rest]) -> utf8(rest)
is_digit(U8('0'..'9')) -> True
is_digit(_) -> False
sign(_..-1) -> Negative
```

## Callbacks

A function is passed straight into a call and never held, so what each
function parameter is, is known where it is passed. A definition taking a
function is made once for each set of callbacks it is handed, as in Ori, and
calling its parameter is a direct call of the callback; a lambda is a
definition of its own, handed what it reads from where it was written. Each
callback's call is then a direct call, read as it would be on its own:
`bytes.count(|byte| ['a', 'e'].contains(byte))` calls `contains` directly. A
recursive call that wraps the callback it was handed in a new lambda
each time round is refused, since it would need a definition for every
round; recurse on data that says what to call instead.

An effect may take an effectful callback, a parameter named with a `!`,
and calls it as an effect; only an effect hands one on, and only to such a
parameter. `List.each!(list, context, visit!)` hands each element to
`visit!` in order, with `context`, the capability or resource the callback
needs: `words.each!(host.stdout, shout!)`. See
[effects](../../../notes/forms/effects.md).

## Packages

A package is its root module's directory and every module it imports from
there. Its root may name the packages it depends on in its header, each a
module base relative to the header's file, as Ori's `app {}` and `lib {}` do:

```
package {
  uses: {
    md5: "../libraries/md5/src/md5"
  }
}

import md5 {md5_hash}
```

Any module of the package may then import `md5`, which is that package's
root module; its inner modules are its own, and importing one is refused. A
dependency's modules resolve their imports from its root, with its own
header's dependencies. Only a package's root module has a header. Whether a
package is an application is whether its entry defines `main!`.

## Expectations

`expect` followed by a body is a claim a module makes of its definitions:
a clause of no parameters answering a `Bool`, bindings allowed, as in Ori.

```
double : Nat -> Nat
double(n) -> n * 2

expect double(2) == 4
expect (
  doubled = [1, 2, 3].map(double)
  doubled.len() == 3
    & doubled.last().ok_or(0) == 6
)
```

An expectation is checked as any definition is, typed and exhaustive,
whenever its package is. No program can name one. `faun test PATH`
builds the package at `PATH` with an entry of its own in place of any `main!`,
which is checked all the same: the entry asks every expectation of every module in the package, those of the
standard library and of packages it depends on aside, and prints the number
of each that does not hold.
The standard library is a package too, and holds expectations of its own.
It is built into the compiler; `FAUN_STD` names a directory to read it from
instead, so the copy being edited is the one asked:
`FAUN_STD=crates/frontend/standard faun test crates/frontend/standard/standard.fn`.
`faun test` runs that for the machine it is on and says where each failing
expectation was written; what the compiler settled while compiling, it
settled before the program ran.

`Host` also has two runners, the quick way to a whole program: `run!` hands
a pure function `{args: List(Str)}`, and `run_stdin!` reads standard input to
its end first and hands `{args: List(Str), stdin: List(U8)}`: the bytes as
they came, so a program hashing or decoding them pays for no text check, and
one wanting text asks `Str.from_utf8` itself. Each prints what the function
answers by its `to_str` and a line's end, and finishes with status nought. A
function declares the fields it reads, `{stdin: List(U8), *}` taking the
input and leaving the arguments; one answering a `Result` prints `Ok(...)` or
`Err(...)`, which says which it was. So `main!(host) -> host.run_stdin!(app)`
is a whole program, and one that must finish with another status writes its
own `main!` and calls `exit!`. Only the host failing finishes otherwise: the
answer not written, or input that cannot be read.

A target answers for smaller primitives than these: moving a run of bytes that
lie in memory, answering how many or `-errno`. Machine lowering builds each
stream routine on its primitive through a scratch region of one run, and keeps
the last error for the host module to ask after. What a routine answers as a
byte string is known to be bytes wherever a program reads them.

An entry's `main!` is `Host -> []`, whether or not it says so: one written
without a signature is given that one, so its `host` is a `Host` from the
start and what it asks of it is found on `Host` without importing it.

`Host` is authority carrying what its target hands the program: `host.args`,
the arguments it was run with, its own name first, read like any record
field. `host.args.len()` is how many there are, and
`host.args.get(1).ok_or("world")` the first after its name. In Barb, `Host` holds
its fields itself, `Host(args: List<Str>)`, and `main!` is the entry as
written. A target hands the entry the arguments as C lays them out, a count
and where their addresses lie, as its startup table says; machine lowering
makes them the list of strings where the entry begins, once, and only for a
program that reads them. One that reads only how many there are is handed the
count alone and makes no list, and one that reads neither is handed nothing.

`Host`'s bodyless methods are the effects the target answers for, called as
`host.stdout.write_all!(bytes)`. Only the host leaves a definition without
clauses: a target answers one by its spelling alone, so one written in any
other module, as a program's own `fd_put!`, would reach the routine at
whatever type it claimed and with no capability in hand, and is refused. `Host` is the authority
a program needs to ask for an effect, not what orders them: its effects
happen in the order they are written. Barb calls each routine with the
`Host` it was handed, as the source says, and keeps the order and number of
calls to anything bodyless. A routine
asked with authority reads nothing of it, so machine lowering hands nothing
for it, and passing `Host` along is not reading what it carries: a program
that never reads `host.args` makes its target produce nothing.
