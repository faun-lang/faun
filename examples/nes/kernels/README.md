# Kernels

Small loops that `src/cli/tests/nes.rs` builds as cartridges and runs in
Mesen. The test compares the cycles of each with a recorded number, so a
change to the code generator shows which kernels became faster and which
slower. `base` only starts, and its cycles are subtracted from the others'.

- `count` counts a byte to 201 and adds it into sixteen bits, 200 times.
- `array` fills 256 bytes with `at * 7 + left` and adds them up, 51 times.
- `move` moves sixteen objects of four bytes and turns them back at the
  walls, 101 times.
- `band` tests whether each of 256 bytes is inside a band and whether it is
  at either edge, 41 times. Its conditions have two tests.
- `find` searches 256 bytes from the first for one value, 200 times. Its
  loop ends early.
- `touch` tests whether each of sixteen boxes touches a moving point, 100
  times. Its condition has four tests on a record.
- `glide` moves eight objects, each with a sixteen-bit position and a
  sixteen-bit speed, 200 times.
- `rand` shifts sixteen bits and combines them with themselves, 4,000 times.

For comparison, the cycles of the same kernels in
[NESFab](https://pubby.games/nesfab.html) 1.8, a language made for the NES:
rand 416,144, array 849,526, band 715,182, count 886,621, find 449,956, move
146,035, touch 85,093 and glide 42,983. It keeps every variable at a fixed
address and has no heap, and uses the 6502's unofficial instructions.
