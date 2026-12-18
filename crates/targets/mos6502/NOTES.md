# MOS 6502 backend notes

## Two machines

Both `mos6502-sim65` and `mos6502-nes` use the same lowering in
`faun-mos6502`. [Machine](src/machine.rs) describes where the two systems
differ. [NES](src/nes.rs) builds the cartridge header, startup routines
and interrupt vectors.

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

The heap and the frames are given their shares where the program is laid
out, in `src/split.rs`. The frames keep what the deepest calls need. Calls
that recur can go as deep as the hardware stack, and where that would be
more than a quarter of the memory, the frames keep a quarter and each
function checks that it has one.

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
  run --target mos6502-nes examples/nes/bricks/main.fn
nix develop .#nes --command cargo nextest run -p faun --test nes --run-ignored all
```

## Where it stands

`just eval::standings` gives the 6502 beside cc65's C, and
[the kernels](../../../examples/nes/kernels/README.md) beside
[NESFab](https://pubby.games/nesfab.html), a language made for the NES.
The aim for a game is a breakout written by hand in assembly,
[NES-Breakout](https://github.com/rsandor/NES-Breakout): 2,289 bytes of
program and 742 cycles a frame.

What moved the 6502 most, for whoever works on it next:

- **Ranges do what NESFab's types do.** A count never past 255 is a byte,
  a comparison of two numbers within one stretch of 256 compares low
  bytes, and nothing is computed above the bits that a reader reads.
- **An edge carries every value in a place of its own.** Packing a
  loop's values past two into a cell cost 61% of the suite's cycles.
- **A call that returns a list returns its words in pairs.** A cell on
  the heap for each call cost some 4,500 cycles.
- **A call passes up to sixteen arguments in pairs of their own.** With
  four, a cell for the rest cost 6% of the suite's cycles, and inflate
  did not fit the machine.
- **A frame at a fixed address where nothing recurs.** A function no
  cycle of calls reaches again has one call live at most, so its frame
  lies in the zero page past every frame a chain of calls to it holds,
  and its slots are pairs. In `tests/ladder.rs` that took two thirds or
  more of the cycles from the rungs without a loop, and a third to a
  half of every rung's bytes. Loops gained little: their slots were
  already copied to pairs around them.
- **A number below twice a constant divisor is divided by comparing.**
  The 6502 divides sixteen bits with a routine of some 600 cycles,
  where a remainder of a sum of two remainders, as in Fletcher's
  checksum, needs one comparison and a subtraction: the ladder's
  checksum went from 1,670 cycles a byte to 132.
- **Reading small programs side by side** found what the suite's totals
  did not: a byte less one computed in sixteen bits, routines nothing
  calls written into the image, and code after a jump that nothing
  reaches.
- **A loop entered by a jump to its question at the bottom measured as
  nothing.** The loops that take the time are already written with the
  question at the bottom, and going round was already one branch. It
  would count only if the flags a stepped byte leaves were kept past a
  label, which the assembler does not do.
- **A loop that may leave from its step keeps its question at the top.**
  Writing its header twice made every image larger for no gain.

What costs most now:

- **A loop that may not go round has its question twice**, once before
  it, where machine IR wrote it again with the question at the bottom.
  Machine IR has no jump into a loop, so having it once is a layout for
  each code generator, which this one has only for the loops machine IR
  leaves as written: see "A loop begun at its question" above.
- **A walk that does not know how long its list is** counts by sixteen
  bits and works each element's address out afresh, where a pointer
  stepped from one to the next would do: a fold, a search past 256.
- **A list is on the heap**, where one whose length never changes could
  lie at an address known before the program runs, each field reached by
  `X` alone.
- **A field changed down one arm of a branch** is copied to where the
  branch answers, where the unchanged one could give up its place.
- **A function that calls itself keeps what a call outlives in its
  frame on the stack**, reached through `FP`, even where the call is down
  an arm seldom taken. One that never does keeps it in the zero page.
- **A count kept in a place** is read from it and written back each turn,
  where `X` could hold it.
- **A small list built each turn** costs 5,300 cycles, nearly all of it
  the heap's.
- **A call past sixteen arguments or four answers** still packs the rest
  into a cell.
- **Every cartridge that builds a list carries the heap and the
  counting**, some 6 KiB. NESFab has neither: every variable has an
  address of its own, and nothing calls itself.

## Potential optimizations

### Sharing a tail through a skipped load

Two paths that load different constants into `A` and then jump to the same place
can share one jump: the first load is followed by `$2C`, the opcode of `bit abs`,
which reads the second load's two bytes as an address and so skips it. That saves
a byte per shared tail, but the skipping path pays four cycles for the `bit`. It
also needs the skipped instruction to be exactly two bytes and `bit`'s flag changes
to be dead. Not worth it unless size is to be traded for cycles.
