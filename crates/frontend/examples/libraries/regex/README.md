# regex

Regular expressions in time linear in the text, by Brzozowski derivatives
and a lazy DFA, after [RE#](https://github.com/ieviev/resharp) and
[roc-regex](https://github.com/grayrest/roc-regex). No backtracking, so no
pattern can take exponential time: `(a*)*b` against a million `a`s takes 2
milliseconds, where Python's `re` takes 3.4 seconds against 26. Beside the
usual syntax, `&` intersects two patterns and `~` complements one, so a
rule that wants lookaheads elsewhere is one pattern here.

The snippets assume `regex` is declared in `package.uses`.

```ruby ignore
import regex {find, replace_all}

# The version a line names, such as `faun 0.4.12`.
version : Str -> Result(Str, _)
version(line) -> Ok(find("[0-9]+\\.[0-9]+\\.[0-9]+", line)?.text)

expect version("faun 0.4.12 (linux)") == Ok("0.4.12")
expect version("faun") == Err(NotFound)
expect replace_all(" +", "a  b   c", " ") == Ok("a b c")
```

Write the pattern where it is used. A pattern written in the call takes
nothing from the walk around it, so the compiler compiles it once, however
often the walk runs, and two patterns written alike are compiled once:
`find("err.*", line)` called for each of 20,000 lines compiles its pattern
once, as a pattern held in a constant would be.

A pattern read at run time, from a user or a file, is compiled by
`Regex.compile` and used through its methods:

```ruby ignore
import regex {Regex}

matching : (Str, List(Str)) -> Result(List(Str), _)
matching(pattern, lines) -> (
  regex = Regex.compile(pattern)?
  Ok(lines.filter(|line| regex.is_match(line)))
)
```

## What it answers

| Function                        | Answers                                   |
| ------------------------------- | ----------------------------------------- |
| `matches(pattern, text)`        | whether the whole text matches            |
| `is_match(pattern, text)`       | whether a match lies anywhere in it       |
| `find(pattern, text)`           | the leftmost-longest match, or `NotFound` |
| `find_all(pattern, text)`       | every match, in order, none overlapping   |
| `count(pattern, text)`          | how many matches `find_all` finds         |
| `replace_all(pattern, t, with)` | the text with every match replaced        |
| `split(pattern, text)`          | the pieces between matches                |

Each answers a `Result`, failing with `BadPattern({at, problem})` where the
pattern is not one: the byte offset where reading it stopped and one of
`Unbalanced`, `UnclosedClass`, `NothingToRepeat`, `RepeatedRepeat`,
`BadRepeat`, `BadEscape`, `BadRange` or `Unsupported`. `BadPattern` is a
tag, so under `?` it joins a caller's own failures, as `find`'s `NotFound`
does in the first snippet.

A match is a `Found`: its `start` and `end`, byte offsets with `end` past
its last byte, and its `text`. On a string, matches start and end between
Unicode scalars, even when the match is empty. A `Regex` has each of
these as a method, and `matched`, the texts alone; and over bytes,
`find_in`, `find_all_in`,
`count_in`, `replace_all_in` and `fold_matches`, which answer offsets
alone and build no `Str`. `fold_matches` hands each match to a function as
it is found and keeps none of them; the others are made of it.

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
| `a&b`                     | what both match                                 |
| `~a`                      | what `a` does not                               |
| `^a`, `a$`                | from the text's start, or to its end            |

`&` binds looser than a sequence and tighter than `|`, as in RE#, so `&` and
`~` meant as themselves are escaped. A match is leftmost-longest, as POSIX
asks, where Perl's, Python's and Rust's are leftmost-first: `a|ab` finds
`ab` in `ab`. A lazy repetition such as `*?` is refused, since the longest
match is the one found.

## Intersection and complement

A text matches `a&b` where it matches both, and `~a` where it does not
match `a`. They come free with derivatives, the derivative of either being
the same operation on its parts' derivatives, and they say directly what
a backtracking engine says with lookaheads, or not at all:

```ruby ignore
import regex {matches, is_match, find}

# Eight or more characters, a digit, a letter, and no space.
strong = ".{8,}&.*[0-9].*&.*[a-z].*&~(.* .*)"
expect matches(strong, "hunter22x") == Ok(True)
expect matches(strong, "hunter 22") == Ok(False)

# Both words, in either order.
expect is_match(".*error.*&.*disk.*", "disk full: error 28") == Ok(True)

# No `--` anywhere.
expect matches("~(.*--.*)", "a--b") == Ok(False)

# A C comment: from `/*` to the first `*/`, whatever lies between.
expect find("/\\*~(.*\\*/.*)\\*/", "a /* one */ b /* two */").map_ok(.text) == Ok("/* one */")

# An identifier that is not a keyword.
expect matches("[a-z_][a-z0-9_]*&~(if|then|else)", "then") == Ok(False)
```

Each holds the match itself, not what is around it: searched for in `if x`,
an identifier that is not a keyword finds `i` and `f`, the longest such at
each place, as there is no `\b` yet to hold a match to a word.

## Limits

- Compiling works out up to 4,096 states of each of a pattern's two
  automata, each 1 KiB of table. A search works out any more it meets as it
  goes, and keeps them only for that search, with no bound but the text: a
  pattern whose automaton is very large, such as `(a|b)*a(a|b){20}`, costs
  memory as the text makes it go to new states.
- A count in braces is at most a thousand, and a repetition straight after
  another, `a**` or `a{2}{3}`, is refused.
- Compiling is done when the program starts, not when it is built: a
  millionth of a second to a few thousandths a pattern, each pattern once.
- Not read yet: captures, lookaround, `\b`, anchors inside a pattern or
  beside a top-level `|`, flags such as `(?i)`, Unicode classes, and a range
  of characters beyond ASCII, which is refused as `Unsupported`; a class may
  list such characters one by one.

## Beside other engines

|                   | this    | RE#     | roc-regex | Rust   | Python      |
| ----------------- | ------- | ------- | --------- | ------ | ----------- |
| Time in the text  | linear  | linear  | linear    | linear | exponential |
| Matches           | longest | longest | longest   | first  | first       |
| `&` and `~`       | yes     | yes     | yes       | no     | no          |
| Captures          | not yet | no      | no        | yes    | yes         |
| Lookaround        | not yet | yes     | yes       | no     | yes         |
| Literal prefilter | no      | yes     | yes       | yes    | some        |

`longest` is leftmost-longest, as POSIX asks, and `first` leftmost-first, the
first alternative that matches. Rust has `\b` though no lookaround.

## How it works

A pattern is a tree, and its derivative by a byte is the pattern matching
whatever may follow that byte. Each tree is built in a normal form, so
derivatives that match alike are equal, and the distinct ones are the
states of a DFA. Bytes no part of the pattern tells apart share a class,
and a state's transitions are worked out a class at a time, then written
for every byte, so a transition is one load from a table indexed by state
and byte.

A search reads the text once from its end with the reversed pattern, which
marks every place a match starts, and then reads forward from each start,
leftmost first, for the longest match there, as RE# and roc-regex do.
Where compiling worked out every state, as it does for most patterns, the
loops read the table alone and never change it.

## Performance

[`bench/run.py`](bench/run.py) times the library beside Rust's `regex`
crate and Python's `re`, each on one thread, after checking that every
program prints the same: the benchmarks game's regex-redux, then one
pattern at a time over prose, then the pattern that sends a backtracking
matcher exponential. Measured 2026-12-02 on one CPU of an otherwise idle
machine, medians of five:

| regex-redux, n = 1,000,000 (10 MB) | Time   | Peak    |
| ---------------------------------- | ------ | ------- |
| Faun, x86-64                       | 326 ms | 86 MiB  |
| Faun, wasm32                       | 417 ms | 84 MiB  |
| Rust, `regex`                      | 124 ms | 52 MiB  |
| Python, `re`                       | 1.21 s | 203 MiB |

| 10 MB of prose                |   Found |  Faun | wasm32 |  Rust | Python |
| ----------------------------- | ------: | ----: | -----: | ----: | -----: |
| `constant`                    |     603 | 21 ms |  33 ms |  3 ms |  15 ms |
| `list\|map\|set\|tree\|graph` |   8,040 | 21 ms |  33 ms |  3 ms |  59 ms |
| `[A-Z][a-z]+`                 | 141,504 | 23 ms |  36 ms | 14 ms |  56 ms |
| `[a-z]+ing`                   |  44,019 | 22 ms |  34 ms | 14 ms |  99 ms |
| `.*compiler.*`                |     603 | 22 ms |  34 ms | 14 ms | 285 ms |
| `[0-9]+(\.[0-9]+)?`           |  47,034 | 21 ms |  33 ms |  4 ms |  75 ms |

| `(a*)*b`, never matching |   Faun | Faun, wasm32 |   Rust | Python |
| ------------------------ | -----: | -----------: | -----: | -----: |
| 26 `a`s                  | 0.3 ms |       4.3 ms | 0.5 ms |  3.4 s |
| 1,000,000 `a`s           | 2.1 ms |       6.1 ms | 0.7 ms |      — |

Faun reads every byte through the automaton, some two nanoseconds a byte
whatever the pattern; Rust skips to where a literal the match must hold
lies, which is most of its lead on the literal and the alternation. A
prefilter of that kind, found from the derivatives, and the scan loop's
code are where the rest is.

## Examples

- [`grep.fn`](examples/grep.fn): Print the lines a pattern matches, the
  matches marked.
- [`bench/patterns.fn`](bench/patterns.fn): Count a pattern's matches in
  standard input.

[API source](src/regex.fn).
