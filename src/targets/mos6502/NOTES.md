# MOS 6502 backend notes

## Two machines

Both `mos6502-sim65` and `mos6502-nes` use the same lowering in
`faun-mos6502`. [Machine](src/machine.rs) lists the differences between the
two systems. [NES](src/nes.rs) builds the cartridge header, startup routines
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

The console has two kilobytes of memory. The code generator uses the zero page,
and the hardware stack is at `$0100`. The sprites are at `$0200`, as the program
last set them, and the cartridge uses `$0300` to `$033F` for itself. The eight
bytes that the table takes off the hardware stack are what an interrupt pushes,
since it can arrive at any time. A program's globals, heap and frames share the
1,216 bytes after that.

`src/split.rs` divides the free memory between the heap and the frames when the
program is laid out. The frames get what the deepest calls need. Recursive calls
can go as deep as the hardware stack allows. If that would take more than a
quarter of the memory, the frames get a quarter, and each function checks that
there is room for its frame.

A store to one of the console's registers uses `sta` with the address itself.
`sta (pair),y` reads the byte that it is about to write, and the PPU's data
register advances on every read. For that reason, `poke!` to an address known at
compile time never goes through a pointer.

### Running a cartridge

You need the emulator [Mesen](https://github.com/nesdev-org/MesenCE) on your
path as `Mesen`. `faun run` opens a cartridge in Mesen's window, where you can
set the keys for the first controller. The tests that play a cartridge run
Mesen without a window, and a script works the controller:

```sh
cargo run --release -- run --target mos6502-nes examples/nes/bricks/main.fn
cargo test -p faun --test nes -- --include-ignored
```

## Where it stands

[The kernels](../../../examples/nes/kernels/README.md) are measured beside
[NESFab](https://pubby.games/nesfab.html), a language made for the NES.
For a whole game, we want to come close to a breakout written by hand in
assembly, [NES-Breakout](https://github.com/rsandor/NES-Breakout): 2,289 bytes
of program and 742 cycles a frame.

These changes made the most difference. The last two entries are ideas that
gained nothing.

- Ranges do the job of NESFab's types. A count that never passes 255 is stored
  in a byte. If two numbers are within the same stretch of 256, comparing them
  compares only the low bytes. Bits that no reader uses aren't computed.
- Each value that is passed along an edge has a place of its own. When a loop
  packed all its values after the second into a cell, the suite took 61% more
  cycles.
- A call that returns a list returns its words in pairs of zero-page bytes.
  Allocating a cell on the heap for each call cost about 4,500 cycles.
- A call passes up to sixteen arguments in pairs of their own. With a limit of
  four, the cell for the rest cost 6% of the suite's cycles, and inflate didn't
  fit the machine.
- A function that isn't part of a cycle of calls has at most one call running
  at a time. Its frame therefore has a fixed address in the zero page, if there
  is room, after every frame that a chain of calls to it can hold, and its slots
  are pairs. In `tests/ladder.rs`, that saved at least two thirds of the cycles
  in the rungs without a loop, and between a third and a half of the bytes in
  every rung. Loops gained little, because their slots were already copied to
  pairs around them.
- If a number is less than twice a constant divisor, it is divided with a
  comparison. The 6502 divides sixteen bits with a routine of about 600 cycles.
  The remainder of a sum of two remainders, as in Fletcher's checksum, needs
  only a comparison and a subtraction. The checksum in the ladder went from
  1,670 cycles a byte to 132.
- Reading small programs side by side showed problems that the suite's totals
  hid. A byte less one was computed in sixteen bits, the image included
  routines that were never called, and there was code after a jump that could
  never run.
- Entering a loop with a jump to a test at its bottom saved nothing. The loops
  that take the most time already have their test at the bottom, and each round
  already took one branch. It would only help if the flags from stepping a byte
  were kept past a label, which the assembler doesn't do.
- A loop that can leave from its step keeps its test at the top. Writing the
  loop's header twice made every image larger and gained nothing.

These cost the most now:

- If a loop may run zero times, its test is in the image twice. Machine IR
  writes the loop with the test at the bottom and puts a copy before it. Machine
  IR can't jump into a loop, so each code generator would have to arrange for a
  single test. This one does that only for the loops that machine IR leaves as
  written.
- If a walk doesn't know how long its list is, it counts in sixteen bits and
  computes the address of each element from the start. A pointer that steps from
  one element to the next would be enough. A fold does this, and so does a
  search past 256 elements.
- Lists are on the heap. A list whose length never changes could have an address
  that is known before the program runs, and `X` alone could then index each
  field.
- If a field changes in one arm of a branch, it is copied to the place where the
  branch returns its result, although the unchanged field could give up its
  place.
- A function that calls itself keeps the values it needs after a call in its
  frame on the stack, and reaches them through `FP`. It does so even if the call
  is in an arm that is seldom taken. A function that never calls itself keeps
  them in the zero page, if there is room.
- A count that is kept in a place is read from it and written back in every
  round, although `X` could hold it.
- Building a small list in each round costs 5,300 cycles, nearly all of them in
  the heap's routines.
- If a call has more than sixteen arguments or four results, the rest are still
  packed into a cell.
- Every cartridge that builds a list includes the code for the heap and for
  counting, about 6 KiB. NESFab has neither, because every variable has its own
  address and no function calls itself.

## Potential optimizations

### Sharing a tail through a skipped load

Two paths that load different constants into `A` and then jump to the same place
can share one jump: the first load is followed by `$2C`, the opcode of `bit abs`,
which reads the second load's two bytes as an address and so skips it. That saves
a byte per shared tail, but the skipping path pays four cycles for the `bit`. The
skipped instruction must be exactly two bytes, and no later code may read the
flags that `bit` changes. This is only worth doing to save bytes at the cost of
cycles.
