# Kernels beside NESFab

Small loops, each written here and in
[NESFab](https://pubby.games/nesfab.html), a language made for the NES
whose author says it writes better 6502 code than any compiler he has
tested. Each is built as a cartridge and run in Mesen until it writes its
result. `base` does nothing but start, and its cycles are subtracted from
the others'. Both sides write the same results.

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

| Kernel | NESFab cycles |
| ------ | ------------- |
| rand   | 416,144       |
| array  | 849,526       |
| band   | 715,182       |
| count  | 886,621       |
| find   | 449,956       |
| move   | 146,035       |
| touch  | 85,093        |
| glide  | 42,983        |

NESFab was 1.8 built with its defaults, which use the 6502's unofficial
instructions.

Faun's cycles and results are recorded in `crates/cli/tests/nes.rs`, and a
test checks them. A change to the code generator shows there as the
kernels it sped up and the ones it slowed.

NESFab keeps every variable at an address of its own, known before the
program runs, and has no heap. A kernel with a list is a few hundred bytes
there. Here the list is on the heap, so the kernel carries the heap's
three kilobytes and reads each field through an address. `touch`, whose
list is built before the program runs and only read, carries no heap.

## Measuring

A cartridge says it is done by writing to an address a script watches: a
Faun one by ending, which writes at `$0305`, and a NESFab one by writing
its result at `$4444`. `MARK` is that address as a number. The flake's
`nes` shell has Mesen, which needs a settings file to exist before it runs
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
