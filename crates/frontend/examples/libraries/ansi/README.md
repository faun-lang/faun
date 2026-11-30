# ansi

Build ANSI terminal styling and cursor controls without assembling escape
sequences by hand.

## Quick start

Save this as `examples/quickstart.fn` in this directory and run
`faun test examples/quickstart.fn`.

```ruby ignore
package {
  uses: {
    ansi: "../src/ansi"
  }
}

import ansi {Ansi, Color, Style, Control}

expect Ansi.escape(Control.cursor_up(3)).to_utf8() == [27, '[', '3', 'A']
expect Ansi.style("warning", [Style.bold]).ends_with("warning")
```

`Ansi.style` adds style sequences without resetting them. Append
`Ansi.reset_style` when you want the styling to stop. `Ansi.color` restores
defaults after its text. Rendering returns text; it does not detect what the
terminal supports.

## Examples

- [`basic.fn`](examples/basic.fn): Render styled text and cursor sequences.

[API source](src/ansi.fn). [UPL-1.0 license](LICENSE).
