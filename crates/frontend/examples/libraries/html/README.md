# html

Build HTML values with named element and attribute constructors and escape
text on rendering.

## Usage

The snippet assumes `html` is declared in `package.uses`.

```ruby ignore
import html {Html, Attribute}

expect Html.div_with([Attribute.class("card")], [Html.text("A&B")]).render() ==
  "<div class=\"card\">A&amp;B</div>"
```

Escaping is for HTML text and quoted attribute values; it does not validate
URL schemes, CSS, or JavaScript. Use fixed trusted names with the
`dangerously_` element and attribute constructors, and only trusted markup
with `dangerously_raw`. Use `render_document` to prepend the doctype.

## Examples

- [`basic.fn`](examples/basic.fn): Render escaped text, attributes and explicit raw content.

[API source](src/html.fn).
