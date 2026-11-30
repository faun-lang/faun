# clap

Parse a command line into a typed record and generate help from the same
option declarations.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    clap: "../src/clap"
  }
}

import clap {Args, Match}

parse(argv) -> (
  args = Args.of(argv)
  args.finish(Match.sequence({
    verbose: args.opt("verbose").short("v").flag().default(False),
    count: args.opt("count").short("n").nat().default(1),
    rest: args.rest()
  }))
)

expect parse(["file.txt", "-n", "3", "-v"]) ==
  Ok({verbose: True, count: 3, rest: ["file.txt"]})
```

Pass only the arguments you want parsed, without the program name. Use `arg()`
for a required option, `opt()` to keep absence explicit, or `default(value)`
to fill it in. Malformed supplied values are errors even with a default.
`finish` returns `Help` for `--help` or `-h`; `--` ends option recognition.

## Examples

- [`basic.fn`](examples/basic.fn): Parse flags, typed options, positional arguments and help.

[API source](src/clap.fn).
