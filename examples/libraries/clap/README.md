# clap

Declare a program's options, positional arguments and commands once, and get a
typed value, the help, and completions for bash, fish and zsh.

A function from `Args` to a `Match` is the declaration. `Program.parse` calls it
twice. The first call has no arguments to read and returns only the
declarations. With all of them known, `-o -v` can be read as the option `-o` with
the value `-v`, and `-vn3` as `-v -n 3`. The second call converts what each
option was given. A Faun value can't contain a function, so a declaration could
not store its conversion for later.

An option is read by the command that declares it. In `tasks --file x list`,
`--file` belongs to `tasks` and has to come before `list`.

Pass only the arguments to parse, without the program name. A malformed value is
an error even where its option has a default. `--help` and `-h` return the help
of the command they follow, and `--` ends option recognition.

## Examples

- [`basic.fn`](examples/basic.fn): Parse flags, typed options, positional arguments and help.
- [`commands.fn`](examples/commands.fn): Choose between commands and print completion scripts.

[API source](src/clap.fn).
