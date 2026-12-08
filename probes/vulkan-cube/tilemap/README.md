# Instanced tile map

Scroll with the arrow keys, switch between terrain and survey with Tab,
reset with Home, and close with Esc.

```sh
FAUN=/path/to/faun ./run.sh array --window
FAUN=/path/to/faun ./run.sh mixed --window
FAUN=/path/to/faun ./verify.sh
```

Requires Faun, SDL 3.2+ development files, `pkg-config`, a C compiler,
`glslangValidator`, and Python for verification. Vulkan on Linux is
verified. Metal shader translation uses `spirv-cross`; it has not been
run on a Mac.

Faun generates a 64×48 map with two layers, authors all four tile pages,
and owns the camera and layer selection. The controller uploads the map and
four source pages once, then answers each input event with five camera bytes.
The adapter loads one graphics pipeline and records one instanced draw:
425 instances, including the extra row and column for smooth scrolling. The
vertex shader reads a packed material byte per tile. The fragment shader
chooses the texture page. There is no per-tile host call or frame-sized
map upload. The window adapter adds a final blit for presentation.

## Two texture layouts, one Faun scene

- **Array:** four same-size layers in one texture, selected by material ID.
- **Mixed:** four textures of different dimensions, at four fixed sampler
  slots. To make pixel comparison meaningful, the test replicates the same
  logical 8×8 art to different physical sizes and samples texel centers.

Both use one scene draw, but the mixed path is **not bindless**. It uses a
four-way shader switch. That gives the portable path room to handle a small
number of heterogeneous pages without exposing raw addresses; it does not
show that fixed bindings will scale to a large heterogeneous material set.

The start-up data sent by Faun is identical in both modes. The adapter
uploads 7,168 bytes of scene data for the array and 9,984 for the mixed
layout, before any driver padding. Those are data counts, not timing
results. The incremental tradeoff for lots of distinct pages is still open:
packing into atlases, drawing in groups, or an opt-in descriptor table.

The verification checks all three captures for exact array/mixed agreement,
checks 1,152 individual tile samples against the Faun scene data, and
requires scrolling and layer selection to change the output.
