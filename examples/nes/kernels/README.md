# Kernels

Small loops that `crates/cli/tests/nes.rs` builds as cartridges, runs in Mesen
and holds to a number of cycles, so a change to the code generator shows there
as the kernels it sped up and the ones it slowed. `base` does nothing but
start, and its cycles are subtracted from the others'.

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

For comparison, the cycles of the same kernels in
[NESFab](https://pubby.games/nesfab.html) 1.8, a language made for the NES:
rand 416,144, array 849,526, band 715,182, count 886,621, find 449,956, move
146,035, touch 85,093 and glide 42,983. It keeps every variable at a fixed
address and has no heap, and uses the 6502's unofficial instructions.
