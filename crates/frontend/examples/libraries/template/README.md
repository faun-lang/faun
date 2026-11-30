# template

Compile small HTML templates into Faun source that can be type-checked with
the rest of the application.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    template: "../src/template"
  }
}

import template {compile_template}

expect compile_template("page", "<p>{{ name }}</p>").is_ok()
```

Double braces escape text; triple braces insert an `Html` value. Conditionals
and loops support one level of blocks. Use trusted templates: literal markup
and embedded Faun expressions are preserved. The generator rejects unsupported
contexts such as unquoted attributes; the generated source still needs to be
compiled.

## Examples

- [`basic.fn`](examples/basic.fn): Read a template from stdin and emit Faun source.

[API source](src/template.fn).
