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
  run --target mos6502-nes crates/frontend/examples/nes/bricks/main.fn
nix develop .#nes --command cargo nextest run -p faun --test nes --run-ignored all
```

### Measured, in Mesen

Brick breaker, `crates/frontend/examples/nes/bricks`: 6,597 bytes of the
cartridge's 32,762, and 1,449 cycles of work a frame, 2,468 at most, of the
29,780 a frame has. No frame is late.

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
bricks drawn as background. Brick breaker is four times its size and
twice its time, with none of those yet.

### Beside NESFab

[NESFab](https://pubby.games/nesfab.html) is a language made for the NES,
and three kernels written in both are in
`crates/frontend/examples/nes/kernels`, with how they are measured, and
eight kernels written in both are there now. A byte counted and summed
takes 1.14 times NESFab's cycles, 256 bytes filled and summed 1.03, and
sixteen records moved 2.67; they began at 2.42, 6.86 and 11.67. The five
added since are from 1.01 to 8.27. What brought them down, in the order
it was done:

- **A loop's next values in their parameters' places**, through the
  conversions Barb's ranges put between a sum and the `continue` carrying
  it, and worked out as late as what reads them allows.
- **What a loop reads out of the frame kept in a pair** while it runs: a
  value a call outlives lives in the frame, twenty cycles a read.
- **A byte times a known number** doubled and added in the accumulator.
- **A conversion that changes nothing a place holds** living where what
  it converts lives, wherever that is, and an address in a pair read
  through that pair.
- **A count never past 255 read as a byte**, and a list's elements
  reached through a pair and `Y`: what an address is of that the loop
  does not change is added up once, and `Y` is the element.
- **A loop going round by the branch that tests it**, a byte stepped
  where it lives, and a carry into a high half by stepping it.
- **Nothing worked out above the bits anything reads**, asked back from
  a value's readers and round loops: a total read as a byte has no high
  half. NESFab does this too.
- **A comparison settled by low bytes** where its two numbers are known
  to lie within one stretch of 256: a count to 256 is a byte stepped and
  branched on. This is from Barb's ranges, which NESFab has no like of:
  there the count is written as a byte that wraps.
- **A store nothing reads taken back** by the assembler, within a run
  nothing branches into or out of: written over before it was read, or
  to a place the lowering says its last reader has read.
- **A function answering four values in pairs.** One answering a list
  made a cell on the heap to carry its two words for every call, some
  4,500 cycles with giving it back.
- **A branch's answer that is one value down every arm** living where
  that value does, found through the conversions and the branches inside
  the arms: a record with one field changed moves only that field.
- **`Y` stepped down as well as up**, and a saturating subtraction that
  cannot borrow written as a subtraction.
- **A program said to be its target's word wide** whatever it holds. One
  with no number laid out by the word never was, so the last optimizing
  left a word known before the program runs as it stood. This is in the
  pipeline every target shares.
- **A loop certain to go round begun without asking.** Written with
  its question at the bottom a loop has it a second time before, for the
  walk over before it starts; a count from nought to a length that is
  never nought has no such walk, and is a body and a question after it.
  This is machine IR's, for every target, and makes each a little
  smaller.
- **A loop that may leave from its step asking where it goes round**, a
  search, where it is certain to go round. Where it is not, its header,
  the longer for what the step reads, would be written twice, which
  made every image larger for no gain the suite showed.
- **A pair moved by bytes**: eight places or more are a byte moved, and
  seven is eight one way and one back.
- **Sixteen-bit fields reached through a pair and `Y`**, as bytes were.
- **A condition of two tests written as two branches.** Where a branch's
  answer is only asked whether it is nought, its arms jump to where the
  reader would have gone.

Across the suite the 6502 runs a quarter fewer cycles for them and its
images are 15% smaller: 1.74 times C's cycles, where it began at 2.42.
Brick breaker's cartridge was then 9,447 bytes and its frame 1,449 cycles,
2,468 at most; they were 13,915 and 1,742 before the first of these.

Compiling for the 6502 takes 14% fewer instructions than it did before
any of this.
Laying a program out takes two rounds, the heap's start being after the
code, and each worked out afresh where every function keeps what it
holds, as did measuring the frames: seven times a program. It is worked
out once and each round starts from a copy. It is still done twice over,
once to say whether the program fits and once to write it.

### A loop begun at its question

A loop machine IR leaves as written asks whether to go on, runs its body,
and jumps back to ask again. `entered_at_its_question` writes one with
the question after the body and begins it by a jump there:

```text
        jmp question
body:   ...
question: ...
        branch to body where it goes on
```

It is the same instructions in the same order, the question's own branch
the one that goes back, and it is how one would write the loop by hand.
It is taken where the first branch the body comes to settles whether it
goes on and what follows is a few instructions: a branch reaches 127
bytes, and past that going round is a branch over a jump again.

It measures as nothing, 0.01% of the suite's cycles either way, though
nine loops in ten are left as machine IR wrote them:

- **The loops that take the time are not among them.** A program's own
  walks are written again with the question at the bottom. What is left
  is mostly the heap's and the naturals' routines, which go round a few
  times.
- **Going round was already one branch in most.** A step that carries
  into a high half branches past the carry, and that branch is sent
  straight to the loop's head where a jump followed it. A list copied a
  word at a time goes round in twelve cycles of overhead either way.

What would make it count is what a count down to nought written by hand
does with it: the step sets the flags the question's branch reads, and
the way in sets them by the load it makes anyway. That needs the flags a
stepped byte leaves to be kept past a label where every way to it
agrees, which the assembler does not do.

### What reading small programs found

Three programs of a dozen lines, built before and after and read side by
side, found what the suite's totals did not:

- **A byte less one was sixteen bits.** `left - 1` on a byte that wraps
  is written as the byte and 256 less one, and was worked out so: thirteen
  instructions a turn for a count down. The 256 is whole bytes, so added
  to what is read as one byte it is nothing, and one less is `dec`: six
  instructions, the loop a hand would write.
- **Routines nothing calls were written.** Legalization puts the heap's
  and the naturals' routines beside a program, and what is worked out
  afterwards leaves some uncalled. They are now given no places and
  written nowhere: the suite's images are 2.2% smaller, brick breaker
  1,939 bytes smaller, and a cartridge that only reads a list made before
  it runs carries no heap at all.
- **Code after a jump with nothing landing on it** is not written.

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
- **A function keeps what a call outlives in its frame**, even where the
  call is down an arm seldom taken: the walk over sixteen records spends
  950 cycles a frame around its loop so.
- **A count kept in a place** is read from it and written back each turn,
  where `X` could hold it.
- **A small list built each turn** costs 5,300 cycles, nearly all of it
  the heap's.
- **A call past four arguments or four answers** still packs the rest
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
