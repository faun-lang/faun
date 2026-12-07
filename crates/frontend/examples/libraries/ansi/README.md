# ansi

Build ANSI terminal styling and cursor controls without assembling escape
sequences by hand.

`Ansi.style` adds style sequences without resetting them. Append
`Ansi.reset_style` when you want the styling to stop. `Ansi.color` restores
defaults after its text. Rendering returns text; it does not detect what the
terminal supports.

## Examples

- [`basic.fn`](examples/basic.fn): Render styled text and cursor sequences.

[API source](src/ansi.fn). [UPL-1.0 license](LICENSE).
