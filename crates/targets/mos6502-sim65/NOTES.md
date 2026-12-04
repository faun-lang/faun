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

### Measured, in Mesen

Brick breaker, `crates/frontend/examples/nes/bricks`, at its first build:
18,651 bytes of the cartridge's 32,762, and 99% of frames ready when the
picture's end came. Its rules alone, under sim65, take 9,845 cycles a frame
of the 29,780 a frame has.

Its first build was 26,024 bytes, with more than twice as many frames
late, for one count: `lay!(_, 48)` stops laying bricks by a clause for the
last number, and the range analysis bounded no count that only an equality
stops, so that one was a natural of any size and the cartridge carried the
routines that add, divide and compare those. The analysis now widens a
growing bound to a number the program tests a value for being, where a
count stepping up to it settles; every other number in the game was
bounded as written, with no width spelled.

What will not fit a frame yet, measured under sim65:

- **A loop carrying more than two values** boxes the rest in a heap cell
  each time round, since `TRANSFER_COUNT` is two: 7,400 cycles a turn where
  two values take 38. A game's state is such a loop.
- **A small list built each turn** costs 5,300 cycles.

Both are the code generator's to fix, and the cartridge's size is the wall
after them.

## Potential optimizations

### Sharing a tail through a skipped load

Two paths that load different constants into `A` and then jump to the same place
can share one jump: the first load is followed by `$2C`, the opcode of `bit abs`,
which reads the second load's two bytes as an address and so skips it. That saves
a byte per shared tail, but the skipping path pays four cycles for the `bit`. It
also needs the skipped instruction to be exactly two bytes and `bit`'s flag changes
to be dead. Not worth it unless size is to be traded for cycles.
