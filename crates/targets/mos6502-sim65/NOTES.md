# MOS 6502 backend notes

## Two machines

The crate is named for sim65, the first machine it wrote for, and holds a
second: `mos6502-nes`, a Nintendo Entertainment System cartridge. Lowering
is shared whole. `src/machine.rs` is the list of what differs, and
`src/nes.rs` the cartridge: its header, the routines it opens with, and the
vectors it ends with.

| What           | sim65                     | NES                      |
| -------------- | ------------------------- | ------------------------ |
| Image          | loaded at `$0200`, in RAM | read-only, from `$8000`  |
| Globals        | in the image, after data  | copied to RAM at `$0340` |
| Heap           | from the image's end      | from the globals' end    |
| Frames' top    | `$FD00`                   | `$0800`                  |
| Leaving        | the simulator's hook      | a routine that stops     |
| Hardware stack | a page                    | a page, less 8 bytes     |
| A program asks | streams, files, arguments | `poke!`, `peek!`, frames |

The console's memory is two kilobytes: zero page is the code generator's,
`$0100` the hardware stack, `$0200` the sprites as the program last set
them, and `$0300` to `$033F` the cartridge's own. The eight bytes of stack
are an interrupt's: it pushes where it arrives. A program's globals, heap
and frames share the 1,216 bytes after.

A store to a register of the console goes by `sta` to the address itself.
`sta (pair),y` reads the byte it is about to write, and the PPU's data
register steps on at every read, so `poke!` to a known address never goes
through a pointer.

### Running a cartridge

Mesen, the emulator, is in the flake's `nes` shell and not the default
one, being a gigabyte to fetch. `faun run` opens a cartridge in its
window, where the first controller's keys are set; the tests that play a
cartridge run it without one, a script holding the controller:

```sh
nix develop .#nes --command cargo run --release -- \
  run --target mos6502-nes crates/frontend/examples/nes/bricks/main.fn
nix develop .#nes --command cargo nextest run -p faun --test nes --run-ignored all
```

### Measured, in Mesen

Brick breaker, `crates/frontend/examples/nes/bricks`: 13,915 bytes of the
cartridge's 32,762, and 1,742 cycles of work a frame, 3,100 at most, of the
29,780 a frame has. No frame is late. Its rules alone, under sim65, take
706 cycles a frame.

It began at 26,024 bytes and 26,249 cycles a frame, one frame in thirty
late, and two changes to the compiler took it from there:

- **One count was a natural of any size.** `lay!(_, 48)` stops laying
  bricks by a clause for the last number, and the range analysis bounded
  no count that only an equality stops, so the cartridge carried the
  routines that add, divide and compare naturals. A parameter is now
  widened to a number its definition tests it for being: 18,652 bytes.
  Every other number in the game was bounded as written, with no width
  spelled.
- **A loop carried two values.** Preparation packed the rest into a cell
  every time round, and so for a branch answering more than two; a game's
  state is nine. An edge now carries what it is written with, each value
  to a place of its own: 1,742 cycles where it was 26,249, and across the
  suite the 6502 runs 61% fewer cycles in images 20% smaller.

What to aim for is a breakout written by hand in assembly,
[NES-Breakout](https://github.com/rsandor/NES-Breakout): 2,289 bytes of
program and 742 cycles a frame, with a title, a score, lives, a pause and
bricks drawn as background. Brick breaker is six times its size and a
little over twice its time, with none of those yet.

What costs most now, measured under sim65:

- **A small list built each turn** costs 5,300 cycles, nearly all of it
  the heap's: three sprites moved by `map` and laid out as a list take
  43,700 cycles, more than a frame.
- **A call past four arguments or one answer** still packs the rest into
  a cell, as an edge did.
- **Every cartridge carries the heap and the counting**, some 10 KiB,
  whatever it allocates.

## Potential optimizations

### Sharing a tail through a skipped load

Two paths that load different constants into `A` and then jump to the same place
can share one jump: the first load is followed by `$2C`, the opcode of `bit abs`,
which reads the second load's two bytes as an address and so skips it. That saves
a byte per shared tail, but the skipping path pays four cycles for the `bit`. It
also needs the skipped instruction to be exactly two bytes and `bit`'s flag changes
to be dead. Not worth it unless size is to be traded for cycles.
