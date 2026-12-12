# regex

Regular expressions in time linear in the text, by Brzozowski derivatives
and a lazy DFA, after [RE#](https://github.com/ieviev/resharp) and
[roc-regex](https://github.com/grayrest/roc-regex). There is no
backtracking, so no pattern can take exponential time. Beside the usual
syntax, `&` intersects two patterns and `~` complements one, so a rule
that needs lookaheads elsewhere is one pattern here.

The API and its `expect` examples are in [`src/regex.fn`](src/regex.fn).
[`examples/grep.fn`](examples/grep.fn) prints the lines a pattern matches.

Write a pattern as a literal in the call that uses it. The compiler
compiles such a pattern once, however often the call runs. Only a pattern
read at run time, from a user or a file, needs to be compiled to a `Regex`
value first.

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

## Decisions

- **A match is leftmost-longest,** as POSIX requires, where Perl's,
  Python's and Rust's are leftmost-first: `a|ab` finds `ab` in `ab`. A
  lazy repetition such as `*?` is rejected, since the longest match is
  the one found.
- **Intersection and complement.** A text matches `a&b` where it matches
  both, and `~a` where it does not match `a`. They cost nothing with
  derivatives: the derivative of either is the same operation on the
  derivatives of its parts. `&` binds looser than a sequence and tighter
  than `|`, as in RE#. A literal `&` or `~` is escaped.
- **A match starts and ends between Unicode scalars** on a string, even
  when the match is empty. Offsets are in bytes.
- **A bad pattern is an error value,** with the byte offset where reading
  stopped and the cause as a tag, so it joins a caller's own errors
  under `?`.
- **Patterns are compiled when the program starts,** not when it is
  built, each pattern once.

## Limits

- Compiling computes up to 4,096 states of each of a pattern's two
  automata, each 1 KiB of table. A search computes any further state it
  meets and keeps it only for that search, with no bound but the text. A
  pattern whose automaton is very large, such as `(a|b)*a(a|b){20}`,
  costs memory as the text reaches new states.
- A count in braces is at most a thousand. A repetition directly after
  another, `a**` or `a{2}{3}`, is rejected.
- Not read yet: captures, lookaround, `\b`, anchors inside a pattern or
  beside a top-level `|`, flags such as `(?i)`, Unicode classes, and a
  range of characters beyond ASCII. A class may list such characters one
  by one.
- Without `\b`, a pattern matches the text itself and not what is around
  it. An identifier that is not a keyword, searched for in `if x`, finds
  `i` and `f`.

## Beside other engines

|                   | this    | RE#     | roc-regex | Rust   | Python      |
| ----------------- | ------- | ------- | --------- | ------ | ----------- |
| Time in the text  | linear  | linear  | linear    | linear | exponential |
| Matches           | longest | longest | longest   | first  | first       |
| `&` and `~`       | yes     | yes     | yes       | no     | no          |
| Captures          | not yet | no      | no        | yes    | yes         |
| Lookaround        | not yet | yes     | yes       | no     | yes         |
| Literal prefilter | no      | yes     | yes       | yes    | some        |

`longest` is leftmost-longest and `first` is leftmost-first, the first
alternative that matches. Rust has `\b` though no lookaround.

## How it works

A pattern is a tree, and its derivative by a byte is the pattern matching
whatever may follow that byte. Each tree is built in a normal form, so
derivatives that match alike are equal, and the distinct ones are the
states of a DFA. Bytes that no part of the pattern distinguishes share a
class. A state's transitions are computed a class at a time and then
written for every byte, so a transition is one load from a table indexed
by state and byte.

A search reads the text once from its end with the reversed pattern, which
marks every place a match starts. It then reads forward from each start,
leftmost first, for the longest match there, as RE# and roc-regex do.
Where compiling computed every state, as it does for most patterns, the
loops read the table alone and never change it.

## Performance

[`bench/run.py`](bench/run.py) times the library beside Rust's `regex`
crate and Python's `re`, each on one thread, after checking that every
program prints the same:

```sh
python3 bench/run.py --cpu 3 --n 1000000
```

Faun reads every byte through the automaton, at the same cost for any
pattern. Rust skips to where a literal that the match must contain lies,
which is most of its lead on literals and alternations. This library has
no such prefilter yet.
