# regex

Regular expressions in time linear in the text, by Brzozowski derivatives
and a lazy DFA, after [RE#](https://github.com/ieviev/resharp) and
[roc-regex](https://github.com/grayrest/roc-regex). There is no
backtracking, so no pattern can take exponential time. Beside the usual
syntax, `&` intersects two patterns and `~` complements one, which can
express many rules that need lookaheads in other engines.

The API and its `expect` examples are in [`src/regex.fn`](src/regex.fn).
[`examples/grep.fn`](examples/grep.fn) prints the lines a pattern matches.

Write a pattern as a literal in the call that uses it. The compiler
compiles such a pattern once, however often the call runs. A pattern
that is read at run time, from a user or a file, should be compiled to a
`Regex` value first.

## Syntax

| Form                      | Matches                                         |
| ------------------------- | ----------------------------------------------- |
| `a`, `é`                  | itself, a scalar of several bytes one character |
| `.`                       | any scalar but `\n`                             |
| `[a-z_]`, `[à-é]`, `[^"]` | a scalar of the class, or of none of it         |
| `\d \w \s`, `\D \W \S`    | an ASCII digit, word or space, or not           |
| `\n \t \r \0`, `\x41`     | a control character, an ASCII byte              |
| `\x{20ac}`                | the scalar with that number                     |
| `\.`, `\*`, …             | the punctuation itself                          |
| `ab`, `a\|b`, `(?:a)`     | in turn, either, grouped                        |
| `(a)`                     | what `a` does, and captures it                  |
| `a*`, `a+`, `a?`          | any number, one or more, at most one            |
| `a{2}`, `a{2,}`, `a{2,5}` | so many times, at most a thousand               |
| `a&b`                     | what both match                                 |
| `~a`                      | what `a` does not                               |
| `^`, `$`                  | the text's start, its end                       |
| `\A`, `\z`                | the same, whatever the flags                    |
| `\b`, `\B`                | a place where a word starts or ends, or not     |
| `(?i)`, `(?m)`, `(?s)`    | see below                                       |

Flags are written before everything else in a pattern, as in `(?im)`, and
apply to all of it. `i` ignores the case of ASCII letters, `m` lets `^` and
`$` match at the start and end of each line, and `s` lets `.` match `\n`.

## Decisions

- A match is leftmost-longest, as POSIX requires: `a|ab` finds `ab` in `ab`.
  In Perl, Python and Rust it is leftmost-first. A lazy repetition such as `*?`
  is rejected, because the longest match is always the one found.
- A text matches `a&b` when it matches both, and `~a` when it does not match
  `a`. Derivatives support both directly: the derivative of either is the same
  operation on the derivatives of its parts. `&` binds looser than a sequence
  and tighter than `|`, as in RE#. A literal `&` or `~` is escaped.
- A match starts and ends between Unicode scalars, in a string and in bytes,
  even when the match is empty. Offsets are in bytes.
- Groups divide the selected match from left to right. In `abcd`, both
  `a` + `bcd` + an empty group and `ab` + `c` + `d` match `(a|ab)(c|bcd)(d*)`.
  The first group takes the longer `ab`, so the captures are `ab`, `c` and `d`.
  A repeated group captures its last repetition.
- An invalid pattern is an error value with the byte offset of the problem and
  its cause as a tag, which `?` combines with a caller's own errors.
- A pattern written as a literal is compiled once, when the program starts and
  not when it is built.

## Limits

- Compiling evaluates the first states of a pattern's automata, enough for
  most patterns to have them all. A search evaluates any further state that
  it reaches, and keeps it only while it reads on from the same place. Only
  the length of the text limits their number. A pattern whose automaton is very
  large, such as `(a|b)*a(a|b){20}`, takes time and memory for the states that
  the text reaches.
- A count in braces is at most a thousand. A repetition directly after
  another, `a**` or `a{2}{3}`, is rejected.
- Lookaround, Unicode classes, flags inside a pattern and named groups are
  rejected. `\w`, `\d`, `\s`, `\b` and `(?i)` apply only to ASCII.
- A group inside a complement captures nothing.

## Beside other engines

|                   | this    | RE#     | roc-regex | Rust   | Python      |
| ----------------- | ------- | ------- | --------- | ------ | ----------- |
| Time in the text  | linear  | linear  | linear    | linear | exponential |
| Matches           | longest | longest | longest   | first  | first       |
| `&` and `~`       | yes     | yes     | yes       | no     | no          |
| Captures          | yes     | no      | no        | yes    | yes         |
| `\b`              | yes     | yes     | yes       | yes    | yes         |
| Lookaround        | no      | yes     | yes       | no     | yes         |
| Literal prefilter | a byte  | yes     | yes       | yes    | some        |

`longest` is leftmost-longest and `first` is leftmost-first, the first
alternative that matches.

## Beside Rust's regex crate

The table gives the time of this library as a multiple of the time of the
[regex](https://docs.rs/regex) crate, so a number below 1 is faster. The
[benchmarks](https://github.com/faun-lang/benchmarks) repository has the
programs, in `libraries/regex`. Rust is built with link-time optimization.

| Case                              | Faun / Rust |
| --------------------------------- | ----------- |
| Replacing every number            | 0.6x        |
| Every word                        | 0.7x        |
| IP addresses                      | 0.7x        |
| Words of 8 to 11 letters          | 1.2x        |
| Words by their ending             | 1.2x        |
| Failed requests in a log          | 1.4x        |
| Log lines, a call for each        | 2.5x        |
| Three groups in every request     | 3.1x        |
| A capitalized word before another | 3.8x        |
| Compiling a pattern               | 6.2x        |
| A common literal                  | 7.8x        |
| A rare literal                    | 11x         |
| Any of five rare words            | 12x         |

## How it works

A pattern is a tree, and its derivative by a byte is the pattern that matches
whatever may follow that byte. Each pattern is stored once, in a normal form, so
derivatives with the same normal form are one pattern. The distinct patterns are
the states of a DFA. Bytes that no part of the pattern distinguishes share a
class, and the DFA's table has a cell for each state and class. A state of a
pattern that looks around it, with `\b` or `^`, also has the kind of the byte
before it.

A search skips to the next place where a match can begin. When every match
begins with the same bytes, it looks for the rarest of them, and otherwise for
any byte that a match can begin with. From there it reads forward for the
longest match. Trying many places where no match begins could take quadratic
time. A search that has tried too many reads the rest of the text once from its
end with the reversed pattern, as RE# and roc-regex do, which marks every place
where a match starts.

Captures are found after the match. The parts of the pattern divide it from the
outside in. To find where one part ends and the next begins, the match is read
forward and backward, unless one of them always has the same number of bytes.
