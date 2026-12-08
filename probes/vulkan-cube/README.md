# NoGFX spike

`nogfx.fn` builds a frame in Faun and submits it as one value. The caller
describes geometry and shader arguments, not binding slots:

```faun
frame = Frame.empty({red: 9, green: 14, blue: 22})
  .draw(Draw.triangle({x: 0.0, y: 0.0, scale: 1.0}))
frame.submit!(output)
```

The examples are a single triangle and two independently rotating cubes.
Build with Faun, SDL 3.2+ development headers, a C compiler, `pkg-config`,
and `glslangValidator`:

```sh
faun test nogfx.fn
FAUN=/path/to/faun ./run.sh triangle --offscreen /tmp/triangle.bmp
FAUN=/path/to/faun ./run.sh cubes --window /tmp/cubes.bmp
```

Vulkan is the default outside macOS; the macOS path uses Metal and also
requires `spirv-cross`. SDL's window mode needs a display server. Use
`NOGFX_BACKEND=vulkan` or `metal` to choose explicitly. `SDL_FLAGS` may
override pkg-config for a private SDL install. With `WASI_RUNNER=wasmtime`,
the examples use WASI instead of a native Faun executable; the renderer is
still native.

## Boundary

A private, length-bounded binary stream stands in for a host call. Each
submission contains the clear color and ordered draws with binary32 pose
arguments. The adapter owns device, swapchain and GPU storage and rejects
malformed packets before recording the frame. No scene logic lives in C.
The Faun `Frame` is a copyable description, not a linear GPU handle, and
`submit!` reports writing the packet, not completing GPU work. The stream
and its 64-draw limit are scaffolding, not a proposed public ABI.

The design borrows a draw argument record and shader-side vertex selection
from [no_gfx](https://github.com/leotmp/no_gfx_api) and
[NoGraphicsAPI](https://github.com/sebbbi/NoGraphicsAPI), not their pointer
or descriptor ABI. Only two built-in geometries are exposed. An actual
host capability, typed buffer and pipeline handles, upload arenas, and
compute-to-indirect rendering are separate follow-up tests.

## Coverage

The Faun examples build for x86-64 Linux, Apple Silicon macOS and WASI.
Linux and WASI produced identical frame streams. Linux renders through
Vulkan; the same shaders also translated to MSL, but Metal runtime and a
Windows build are not verified. Faun has no native Windows target.

## GPU-driven grid

`GridFrame.cull` sends nine bytes: clear color, candidate count and animation
phase, with a format header. The compute shader compacts visible IDs into a
storage buffer and writes the indirect draw arguments. The render pass reads
both buffers without a CPU readback in between. The runner allocates the GPU
buffers once and asks SDL to cycle their backing storage if a submission still
uses it. The final captured image is read back only for verification.

```sh
FAUN=/path/to/faun ./run.sh grid --offscreen /tmp/grid.bmp
python3 check_grid.py /tmp/grid.bmp
```

This checks all 64 cell centers against the expected visibility. The grid is
one built-in pipeline, not a general command graph, and imports no pointers
into Faun. The pipeline's compute-to-draw dependency is expressed by the
native adapter. Supporting arbitrary GPU work next means exposing that
dependency through typed buffers and pass arguments.

## CPU packing

On Linux, `FAUN=/path/to/faun python3 bench/run.py` compares scene generation,
packing and writing with a C implementation. It checks byte equality first.
Nine interleaved runs of 50,000 frames, output to `/dev/null`, yielded these
median microseconds per frame on the test machine:

| Draws | Original Faun | One-pass Faun | C |
| ---: | ---: | ---: | ---: |
| 2 | 0.24 | 0.14 | 0.09 |
| 16 | 1.33 | 0.41 | 0.14 |
| 64 | 5.00 | 1.35 | 0.28 |

The original encoder reversed the draw list and flattened several temporary
lists per draw. One prepend per draw produces the same bytes. The C baseline
writes to a fixed buffer, so this measures the whole CPU path, not just
instruction selection. GPU throughput and a real in-process host boundary
are not measured. Neither a small absolute gap nor a large ratio on this
probe settles performance for large scenes.

## What belongs in Faun

Frame construction, draw description, culling parameters and resource policy
can be ordinary Faun. The GPU driver boundary still needs ownership rules
beyond pure values: device-scoped names must reject stale uses, a submission
must retain what it references through completion, and shader-visible memory
needs a defined layout. A faster compiler alone does not provide any of these.

Leave shader authorship open. A small first test is to lower a pure, first-order
vertex transform from Faun to [WGSL](https://www.w3.org/TR/WGSL/) and compare
its outputs with the existing shader. Give that subset fixed-size scalars and
vectors and an explicit layout, rather than porting the host runtime to the
GPU. Workgroup storage, atomics and barriers need separate semantics and
uniformity checks; unbounded recursion, heap lists and arbitrary precision
numbers should not silently enter that subset.
