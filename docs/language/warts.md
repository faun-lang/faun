# Known warts

Problems in the language as it is, with no good answer yet. What goes wrong
silently comes first. The last three are errors when compiled.

## A use elsewhere can change a constant's value

```ruby
chunk = 64 * 1024
expect "${chunk}" == "0"

fits : U16 -> Bool
fits(size) -> size < chunk
```

Uses across the program decide [the one type](types.md#inference) of an
unsigned constant. `fits` makes `chunk` a `U16`, where the product wraps to 0.
Without `fits` it is 65536. The use may be in another package, so a library
that passes its own tests can be wrong in the program that imports it.

- **Live with it:** give every exported constant a signature.
- **Considered:** a type at each use was tried, and one name then had two
  types. Deciding arithmetic where it is written is open.

## `Nat` subtraction finds the wrong element

```ruby
repeats : (List(Nat), Nat) -> Bool
repeats(xs, i) -> xs.get(i) == xs.get(i - 1)
expect repeats([4, 5], 0)

change(before, after) -> after - before
expect change(5, 3) == 0
expect change(5, 3) + -1 == -3
```

`0 - 1` is `0`, so the element before the first is the first, and a lookup
that should miss succeeds. In the last line, `-1` makes every numeral an
`Int`, so the same call is `-2`.

- **Live with it:** use `checked_sub`, or write `Int` in the signature.
- **Considered:** returning an `Int` or a `Result`
  [burdens every countdown](numbers.md#why).

## What cannot happen still needs a value

```ruby
expect [1, 2, 3].get(3).ok_or(0) == 0
expect [1, 2, 3].set(3, 9) == [1, 2, 3]
```

A program that knows its index is in range writes `ok_or(0)`. When it is
wrong, it continues with a plausible number, and a write past the end is lost.

- **Live with it:** pass the `Error` on with `?`, and compare the index with
  `size()` before a write that matters.
- **Considered:** accepting what the compiler can prove would let
  [an optimization decide what compiles](patterns.md#why). An `expect` in a
  body and [sizes in types](types.md#why-no-dependent-types) are open.

## A check above an effect may guard nothing

```ruby ignore
_ = approved(order)
launch!()
```

If `approved` never returns, `launch!` may still run, since nothing needs the
result. The [contract](computation.md#loops-that-never-end) says what does
hold an effect back. Under it, a line may also be printed before a sum written
above it that never ends. Work that hangs on a line of input may hide a read
error further down.

- **Live with it:** test the result, `if approved(order) then launch!() else
  {}`, with arms that differ.
- **Considered:** checking that recursion ends
  [rejected correct programs](computation.md#why-is-termination-not-checked).
  Running all pure work as written would forbid skipping any.

## A name in a pattern never compares

```ruby
starts_with : (List(Nat), Nat) -> Bool
starts_with(xs, target) -> xs.first() is Ok(target)
expect starts_with([1], 5)
```

`Ok(target)` binds a new `target`, so this asks only whether there is a first
element. There is no warning, and code after the test reads the new `target`.

- **Live with it:** write `is Ok(==target)`.
- **Considered:** refusing to bind a name already in scope was tried. It
  caught this, but each step of a computation then needed
  [a name of its own](patterns.md#binding-again).

## A missing comma can be a subtraction

```ruby
offsets = [10, 20
  -5]
expect offsets == [10, 15]
```

A line break means nothing, so the list has two elements.

- **Live with it:** end every line of a list with a comma.
- **Considered:** letting spaces decide what `-` means
  [was the rule](../../crates/syntax/README.md#for-a-reader), and `a -b` was
  then not `a - b`.

## A misspelled failure is a new failure

```ruby
port : List(Nat) -> Result(Nat, _)
port(ports) -> ports.first().set_error(Mising)

described : Result(Nat, _) -> Str
described(result) -> result is (
  Ok(n) then "port ${n}"
  Error(Missing) then "no port"
  Error(_) then "failed"
)
expect described(port([])) == "failed"
```

A [tag](data.md#tags) needs no declaration, `_` accepts any, and the
catch-all takes it. Without either, the compiler suggests `Missing`.

- **Live with it:** write out an exported function's errors, and match them
  without a catch-all.
- **Considered:** a declared error type catches this, but does not join with
  others at a `?`.

## An `Error` can pass for a result

```ruby ignore
lines.each!(|line| file.write!(line))  # drops every write error
main!(host) -> host.run!(total)        # prints an Error, with status 0
host.println!("total: ${total}")       # total: Error(Malformed)
```

A `Result` discarded on its own line is a warning. These pass it to something
that accepts any type, so nothing is said.

- **Live with it:** use `try_each!` and `try_run!`, and `?` before a splice.
- **Considered:** a [bound](types.md#why) cannot exclude a type, and showing a
  `Result` is useful when debugging. A warning for each of the three is open.

## Equality is not what it seems

```ruby
expect -1.0 * 0.0 != 0.0
expect F64.nan > 100.0

a = Map.of_list([(1, "x"), (2, "y")])
b = Map.of_list([(2, "y"), (1, "x")])
expect a == b & a.to_list() != b.to_list()
```

A guard `run == 0.0` before a division lets `-0.0` through, and the quotient
is infinite. The NaN passes `speed > limit`. Two equal maps can print and
iterate differently.

- **Live with it:** test for zero with `numeric_equals`. Use a `SortedMap`
  where the order of entries reaches the output.
- **Considered:** IEEE 754's equality [cannot serve a key](numbers.md#why).
  Comparing the order of entries would make sets of the same members unequal.

## A deep recursion works until it is edited

```ruby ignore
sizes([text, *rest]) -> [text.size(), *sizes(rest)]
numbers([text, *rest]) -> Ok([Nat.from_str(text)?, *numbers(rest)?])
```

Neither is a [tail call](computation.md#tail-calls-and-repetition). `sizes`
takes any length, because the compiler turns it into a loop, which it does not
promise. `numbers` works on short lists, and overflows the stack on a million
lines. `x + total(rest)` takes any length of `Nat`, but overflows on `F64`.

- **Live with it:** where the length comes from input, use `map`, `try_map`
  or `fold`, or carry the result in a parameter.
- **Considered:** adding floats in another order changes the sum, so no
  optimization covers every case. Marking a required tail call is open.

## A resource in a public type breaks its users

```ruby ignore
Session : {name: Str, file: InputFile}  # `file` is new in this release

s = begin!(files, "log")?               # so this caller leaves a file open
Ok(s.label())
```

A value that contains a [resource](effects.md#resources) is one. A new
resource in a type, sealed or not, or in what a function returns, is an error
for each caller that drops the value, uses it twice, applies another `?`
before closing it, or derives `equals` or `inspect` over it. A type that
stores one becomes a resource for its own users. Code that is passed the value
and only reads it still compiles, with `*` too. The error can be in another
dependency, and can name a type that only a private field has.

- **Live with it:** give a type that may come to own something a `close!`
  from the start, and count a new resource as a major version.
- **Considered:** closing implicitly [would hide its failure](effects.md#why).

## A signature does not say what happens to a resource

```ruby ignore
pick : (a, a, Bool) -> (a, a)
pick(x, y, swap) -> if swap then (y, x) else (x, y)  # accepts two files
pick(x, y, swap) -> (if swap then y else x, if swap then x else y)  # does not
```

The checker reads each body. A function that starts or stops closing the file
it is passed breaks its callers under the same signature. A generic function
can stop accepting resources though it returns the same values, and the error
is then inside `pick`, whose author tested it with numbers. In `std`, a list of
files can be mapped and reversed, but not sorted, and a `Map` accepts none.

- **Live with it:** document what a function consumes, and test a generic
  function with a file if files are meant to work.
- **Considered:** signatures say nothing about borrowing
  [on purpose](effects.md#resources). A mark on type parameters alone is open.

## A new failure breaks its callers

If `load : Str -> Result(Nat, _)` starts to return `Error(TooLarge)`, callers
that list its failures, in a signature or in arms, must change. A library
cannot say that its list may grow, since
[a result has no `*`](types.md#rows). With `_`, the signature of `load` stays
the same, so its author may not notice.

- **Live with it:** write out an exported function's errors.
- **Considered:** a sealed error type can grow, but callers cannot match it.
  [Comparing two releases](modules.md#open-questions) would tell the author
  and not spare the callers.
