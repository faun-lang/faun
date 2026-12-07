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

| Kernel | NESFab cycles | Faun cycles | Ratio | At first | Faun bytes |
| ------ | ------------- | ----------- | ----- | -------- | ---------- |
| rand   | 416,144       | 421,002     | 1.01  | 4.36     | 143        |
| array  | 849,526       | 874,212     | 1.03  | 6.86     | 3,524      |
| band   | 715,182       | 793,541     | 1.11  | 1.41     | 127        |
| count  | 886,621       | 1,013,510   | 1.14  | 2.42     | 72         |
| find   | 449,956       | 748,966     | 1.66  | 4.24     | 3,360      |
| move   | 146,035       | 386,893     | 2.65  | 11.67    | 3,790      |
| touch  | 85,093        | 379,227     | 4.46  | 5.17     | 512        |
| glide  | 42,983        | 351,114     | 8.17  | 11.79    | 3,582      |

NESFab was 1.8 built as it comes, which uses the 6502's unofficial
instructions. Its `count`, `array` and `move` are 38, 64 and 238 bytes.

Faun's cycles and answers are recorded in `crates/cli/tests/nes.rs`,
which a test holds them to: a change to the code generator shows there
as the kernels it sped and the ones it slowed.

What is left:

- **count** goes round in 25 cycles to NESFab's 22. NESFab leaves the
  count in `A` from one turn to the next and knows the carry is clear
  where the loop's own branch came round; here each turn reads the total
  and the count from their places.
- **find** goes round in 29 cycles to NESFab's 17. It asks whether it is
  at the end of the list each turn, which NESFab's does not, and its
  count is sixteen bits because it answers 256 where nothing is found.
- **move** is some 190 cycles a thing to NESFab's 90, and 950 a frame
  around them. A field changed down one arm is copied to where the branch
  answers; every field is written back, changed or not; and the walk is a
  function called each frame, which keeps what it is handed in its frame.
- **touch** walks its boxes by a count of sixteen bits, since a fold does
  not know how long its list is, so each box's address is worked out
  afresh: 240 cycles a box to NESFab's 53. A pointer stepped from box to
  box would do.
- **glide** is 150 cycles a thing to NESFab's 27. NESFab keeps each field
  of every thing in an array of its own at an address known before the
  program runs, and adds one to the other where they lie; here the list
  is on the heap, and each field is read into a place, added, and written
  back, the unchanged one too.
- NESFab keeps every variable at an address of its own and has no heap, so
  a kernel with a list is a few hundred bytes there and carries the heap's
  three kilobytes here. `touch`, whose list is made before the program runs
  and only read, carries none of it.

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
