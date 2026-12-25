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

- **A match is leftmost-longest,** as POSIX requires, where Perl's,
  Python's and Rust's are leftmost-first: `a|ab` finds `ab` in `ab`. A
  lazy repetition such as `*?` is rejected, since the longest match is
  the one found.
- **Intersection and complement.** A text matches `a&b` where it matches
  both, and `~a` where it does not match `a`. They cost nothing with
  derivatives: the derivative of either is the same operation on the
  derivatives of its parts. `&` binds looser than a sequence and tighter
  than `|`, as in RE#. A literal `&` or `~` is escaped.
- **A match starts and ends between Unicode scalars,** in a string and in
  bytes, even when the match is empty. Offsets are in bytes.
- **Groups divide the match from left to right.** Of two parts in sequence,
  the first takes as much of the match as it can, so `(a|ab)(c|bcd)` captures
  `ab` and `c` in `abcd`. A group that is repeated has its last round.
- **A bad pattern is an error value,** with the byte offset where reading
  stopped and the cause as a tag, so it joins a caller's own errors
  under `?`.
- **Patterns are compiled when the program starts,** not when it is
  built, each pattern once.

## Limits

- Compiling evaluates the first states of a pattern's automata, enough for
  most patterns to have them all. A search evaluates any further state it
  meets and keeps it only while it reads on from the same place, with no
  bound but the text. A pattern whose automaton is very large, such as
  `(a|b)*a(a|b){20}`, takes time and memory for the states the text reaches.
- A count in braces is at most a thousand. A repetition directly after
  another, `a**` or `a{2}{3}`, is rejected.
- Lookaround, Unicode classes, flags inside a pattern and named groups are
  rejected. `\w`, `\d`, `\s`, `\b` and `(?i)` know ASCII alone.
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

The time this library takes as a multiple of the time the
[regex](https://docs.rs/regex) crate takes, so below 1 is faster. The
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

A pattern is a tree, and its derivative by a byte is the pattern matching
whatever may follow that byte. Each pattern met is kept once, in a normal
form, so derivatives that match alike are the same one, and the distinct ones
are the states of a DFA. Bytes that no part of the pattern distinguishes share
a class, and the DFA's table has a cell for each state and class. A state that
looks around it, for `\b` or `^`, also has the kind of the byte before it.

A search skips to the next place a match can begin. Where every match begins
with the same bytes, it looks for the rarest of them, and otherwise for any
byte that a match can begin with. From there it reads forward for the longest
match. Trying many places in vain could take quadratic time, so a search that
does reads the rest of the text once from its end with the reversed pattern,
as RE# and roc-regex do. That marks every place where a match starts.

Captures are found after the match. The parts of the pattern divide it
from the outside in. A division reads the match forward and backward, unless
one side always has the same number of bytes.
