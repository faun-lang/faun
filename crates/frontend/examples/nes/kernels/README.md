# Kernels beside NESFab

Three small loops, each written here and in
[NESFab](https://pubby.games/nesfab.html), a language made for the NES
whose author says it writes better 6502 code than any compiler he has
tested. Each is built as
a cartridge and run in Mesen until it leaves its answer; `base` does
nothing but start, and its cycles and bytes are taken off the others'.
Both sides leave the same answers: 32, 128 and 83.

- **count:** a byte counted to 201 and added into sixteen bits, 200 times.
- **array:** 256 bytes filled with `at * 7 + left` and added up, 51 times.
- **move:** sixteen things of four bytes, moved and turned back at the
  walls, 101 times.

| Kernel | NESFab cycles | Faun cycles | Ratio | NESFab bytes | Faun bytes |
| ------ | ------------- | ----------- | ----- | ------------ | ---------- |
| count  | 886,621       | 1,015,115   | 1.14  | 38           | 94         |
| array  | 849,526       | 878,633     | 1.03  | 64           | 8,534      |
| move   | 146,035       | 413,115     | 2.83  | 238          | 8,816      |

Before the 6502's loops were worked on they were 2.42, 6.86 and 11.67.
NESFab was 1.8 built as it comes, which uses the 6502's unofficial
instructions.

What is left:

- **count** goes round in 25 cycles to NESFab's 22. NESFab leaves the
  count in `A` from one turn to the next and knows the carry is clear
  where the loop's own branch came round; here each turn reads the total
  and the count from their places.
- **array** is level: the fill is 39 cycles a byte to NESFab's 42 and the
  sum 24 to its 23.
- **move** is 200 cycles a thing to NESFab's 90, and 950 a frame around
  them. `x >= 240 | x < 8` is worked out as a one or a nought and then
  tested, where two branches would do; a field changed down one arm is
  copied to where the branch answers; every field is written back, changed
  or not; and the walk is a function called each frame, which keeps what
  it is handed in its frame.
- NESFab keeps every variable at an address of its own and has no heap, so
  `array` and `move` are a few hundred bytes there and carry the heap's
  nine kilobytes here.

## Measuring

A cartridge says it is done by writing somewhere a script watches: a Faun
one by ending, which writes at `$0305`, and a NESFab one by writing its
answer at `$4444`. `MARK` is that address as a number. The flake's `nes`
shell has Mesen, which wants a settings file to exist before it will run
without a window:

```sh
mkdir -p /tmp/mesen/.config/Mesen2 && echo '{}' > /tmp/mesen/.config/Mesen2/settings.json
faun build --target mos6502-nes -o count count.fn
HOME=/tmp/mesen MARK=773 Mesen --testRunner time.lua count.nes \
  --enableStdout --doNotSaveSettings --timeout=60 \
  --nes.port1.type=NesController --debug.scriptWindow.allowIoOsAccess=true
```

NESFab is built from [its source](https://github.com/pubby/nesfab) with
GCC, Boost and Make, and then `nesfab -o count.nes count.fab` with
`MARK=17476`. The bytes a kernel takes are the bytes of the cartridge's
program that are not its fill, less `base`'s.
