# Kernels beside NESFab

Small loops, each written here and in
[NESFab](https://pubby.games/nesfab.html), a language made for the NES
whose author says it writes better 6502 code than any compiler he has
tested. Each is built as
a cartridge and run in Mesen until it leaves its answer; `base` does
nothing but start, and its cycles are taken off the others'.
Both sides leave the same answers.

- **count:** a byte counted to 201 and added into sixteen bits, 200 times.
- **array:** 256 bytes filled with `at * 7 + left` and added up, 51 times.
- **move:** sixteen things of four bytes, moved and turned back at the
  walls, 101 times.
- **band:** 256 bytes, each asked whether it is inside a band and whether
  it is at either edge, 41 times: conditions of two tests.
- **find:** a byte looked for among 256 from the first, 200 times: a loop
  left early.
- **touch:** sixteen boxes and a point moving past them, each asked
  whether it touches, 100 times: a condition of four tests on a record.
- **glide:** eight things, each sixteen bits of place stepped by sixteen
  of speed, 200 times.
- **rand:** sixteen bits shifted and folded into themselves, 4,000 times.

| Kernel | NESFab cycles | Faun cycles | Ratio | Faun bytes |
| ------ | ------------- | ----------- | ----- | ---------- |
| array  | 849,526       | 878,633     | 1.03  | 8,534      |
| count  | 886,621       | 1,015,115   | 1.14  | 94         |
| band   | 715,182       | 1,007,734   | 1.41  | 260        |
| move   | 146,035       | 413,115     | 2.83  | 8,816      |
| find   | 449,956       | 1,905,831   | 4.24  | 8,331      |
| rand   | 416,144       | 1,815,578   | 4.36  | 329        |
| touch  | 85,093        | 439,531     | 5.17  | 7,537      |
| glide  | 42,983        | 506,821     | 11.79 | 8,515      |

The first three began at 2.42, 6.86 and 11.67, before the 6502's loops
were worked on. NESFab was 1.8 built as it comes, which uses the 6502's
unofficial instructions. Its `count`, `array` and `move` are 38, 64 and
238 bytes.

Faun's cycles and answers are recorded in `crates/cli/tests/nes.rs`,
which a test holds them to: a change to the code generator shows there
as the kernels it sped and the ones it slowed.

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
- **band**, **find**, **touch**, **glide** and **rand** are as first
  measured, with nothing yet done for them.
- NESFab keeps every variable at an address of its own and has no heap, so
  a kernel with a list is a few hundred bytes there and carries the heap's
  eight kilobytes here.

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
