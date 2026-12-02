# regex

Match, find, count, replace and split text by regular expressions, in time
linear in the text: no backtracking, so `(a*)*b` against a long run of `a`s
costs what `ab` does. Beside the usual syntax, `&` intersects two patterns
and `~` complements one.

The snippet assumes `regex` is declared in `package.uses`.

```ruby ignore
import regex {Regex}

# The version a line names, such as `faun 0.4.12`.
version : Str -> Result(Str, _)
version(line) -> (
  pattern = Regex.compile("[0-9]+\\.[0-9]+\\.[0-9]+")?
  Ok(pattern.find(line)?.text)
)

expect version("faun 0.4.12 (linux)") == Ok("0.4.12")
expect version("faun") == Err(NotFound)
```

`Regex.compile(pattern)` answers a `Regex`, or `BadPattern` with the byte
offset where reading stopped and why: `Unbalanced`, `UnclosedClass`,
`NothingToRepeat`, `RepeatedRepeat`, `BadRepeat`, `BadEscape`, `BadRange` or
`Unsupported`. `BadPattern` is a tag, so under `?` it joins a caller's own
failures, `NotFound` among them.

A compiled pattern answers `matches` (the whole text), `is_match`
(anywhere), `find` and `find_all`, each match a `Found` with its `start`,
`end` and `text`, `matched` (the texts alone), `count`, `replace_all` and
`split` over a `Str`. Over bytes, `find_in`, `find_all_in`, `count_in`,
`replace_all_in` and `fold_matches` answer offsets alone and build no `Str`.
Offsets are byte offsets. `fold_matches` hands each match to a function as
it is found and keeps none of them; the others are made of it.

Compile a pattern where it is used: a call whose pattern is written where
it is takes nothing from the walk around it, so the compiler works it out
once, however often the walk runs, and two patterns written alike are
compiled once.

## Syntax

| Form                      | Matches                                         |
| ------------------------- | ----------------------------------------------- |
| `a`, `é`                  | itself, a scalar of several bytes one character |
| `.`                       | any scalar but `\n`                             |
| `[a-z_]`, `[^"\\]`        | a scalar of the class, or of none of it         |
| `\d \w \s`, `\D \W \S`    | an ASCII digit, word or space, or not           |
| `\n \t \r \0`, `\x41`     | a control character, an ASCII byte              |
| `\.`, `\*`, …             | the punctuation itself                          |
| `ab`, `a\|b`, `(?:a)`     | in turn, either, grouped                        |
| `a*`, `a+`, `a?`          | any number, one or more, at most one            |
| `a{2}`, `a{2,}`, `a{2,5}` | so many times, at most a thousand               |
| `a&b`                     | what both match: `.*\d.*&.*[a-z].*`             |
| `~a`                      | what `a` does not: `~(.*--.*)`                  |
| `^a`, `a$`                | from the text's start, or to its end            |

`&` binds looser than a sequence and tighter than `|`, as in RE#, so `&` and
`~` meant as themselves are escaped. A match is leftmost-longest, as POSIX
asks, where Perl's, Python's and Rust's are leftmost-first: `a|ab` finds
`ab` in `ab`. Groups capture nothing, and a lazy repetition such as `*?`
is refused, since the longest match is always the one found.

Not read yet: captures, lookaround, `\b`, anchors inside a pattern or
beside a top-level `|`, flags such as `(?i)`, Unicode classes, and a range of
characters beyond ASCII, which is refused as `Unsupported`; a class may list
such characters one by one.

## How it works

A pattern is a tree, and its derivative by a byte is the pattern matching
whatever may follow that byte, after Brzozowski. Each tree is built in a
normal form, so derivatives that match alike are equal, and the distinct
ones are the states of a DFA. Compiling works out up to 4,096 states, and a
search works out any others it meets. A transition is one load from a
table indexed by state and byte.

A search reads the text once from its end with the reversed pattern, which
marks every place a match starts, and then reads forward from each start
for the longest match there, after
[RE#](https://github.com/ieviev/resharp) and
[roc-regex](https://github.com/grayrest/roc-regex). Intersection and
complement come free with derivatives, since the derivative of either is the
same operation on the derivatives.

## Performance

[`bench/regex-redux.fn`](bench/regex-redux.fn) is the benchmarks game's
regex-redux: on what `fasta` writes, it strips the headers and line breaks,
counts nine patterns and makes five substitutions.
[`bench/run.py`](bench/run.py) times it beside Rust's `regex` crate and
Python's `re`, on one thread each, after checking that all three print the
same:

| regex-redux, n = 1,000,000 (10 MB) | Time   | Peak    |
| ---------------------------------- | ------ | ------- |
| Faun, x86-64                       | 457 ms | 85 MiB  |
| Faun, wasm32                       | 668 ms | 104 MiB |
| Rust, `regex`                      | 193 ms | 52 MiB  |
| Python, `re`                       | 1.9 s  | 203 MiB |

Measured on a busy machine, medians of five on one CPU. Rust skips to likely
starts with a literal prefilter, where Faun reads every byte through the
automaton, about thirteen instructions a byte.

## Examples

- [`grep.fn`](examples/grep.fn): Print the lines a pattern matches, the
  matches marked.

[API source](src/regex.fn).
