# clap

Parse a command line into a typed record and generate help from the same
option declarations.

Pass only the arguments to parse, without the program name. A malformed
value is an error even where its option has a default. `--help` and `-h`
return help, and `--` ends option recognition.

## Examples

- [`basic.fn`](examples/basic.fn): Parse flags, typed options, positional arguments and help.

[API source](src/clap.fn).
