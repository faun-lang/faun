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

The grid describes which pass produces an indirect result and which pass
consumes it. The names are local to the frame, not GPU resource handles:

```faun
visible = Indirect.named(0)
plan = Plan.build(clear, [
  Pass.cull(visible, {candidates: 53, phase: tick}),
  Pass.draw_indirect(visible),
])?
plan.submit!(output)
```

The Faun planner checks order and rejects missing or duplicate names before
writing anything. It turns names into dense slots. The adapter validates the
packet again and maps each slot to a separate pair of reusable GPU buffers.
The compute shader writes visible IDs and draw arguments; the render pass
reads both without a CPU readback or wait between passes. Consecutive draws
share a render pass. A compute pass between draws ends the render pass; the
next one loads its attachments rather than clearing them again.

```sh
FAUN=/path/to/faun ./run.sh grid --offscreen /tmp/grid.bmp
python3 check_grid.py /tmp/grid.bmp
FAUN=/path/to/faun ./run.sh grid-pair --window /tmp/pair.bmp
python3 check_grid.py /tmp/pair.bmp pair
```

The first grid checks all 64 cells and expects 26 visible. The second runs two
complementary culls into separate slots before drawing either one, then draws
them in reverse order and checks that all 53 candidates appear. A slot cannot
accidentally refer back to the previous frame's results: each frame declares
its own producers.

This is a small ordered API, not a general render graph. There is one
built-in compute pipeline, one writer per named result, and fixed budgets of
four outputs and sixteen passes. No pointers or lifetimes are added to Faun.
Long-lived handles, arbitrary shader access, readback custody and device-loss
recovery remain adapter/API work; runtime GPU completion is not inferred from
the plan. Interleaving compute and render forces attachment store/load, so
a plan that is correct is not necessarily cheap on a tiled GPU.

## CPU packing

On Linux, `FAUN=/path/to/faun python3 bench/run.py` compares scene generation,
packing and writing with a C implementation. It checks byte equality first.
Nine interleaved runs of 50,000 frames, output to `/dev/null`, yielded these
median microseconds per frame on the test machine:

| Draws | Original Faun | One-pass Faun |    C |
| ----: | ------------: | ------------: | ---: |
|     2 |          0.24 |          0.14 | 0.09 |
|    16 |          1.33 |          0.41 | 0.14 |
|    64 |          5.00 |          1.35 | 0.28 |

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

## Texture viewer

The [texture viewer](viewer/README.md) exercises file hot reload, Faun-owned
pan and zoom, and replacement of a shared image with two older submissions
still in flight. Its regression test uses three per-frame captures rather
than checking only the last image.

## Tile map

The [tile map](tilemap/README.md) compares one texture array with four
different-size textures. Both share the same Faun controller, map, and
materials and produce the same pixels with one instanced scene draw.

## Small glTF viewer

The [glTF viewer](gltf/README.md) imports a Khronos test asset in Faun and
checks that the renderer gets depth, winding, and texture wrap right. Its
verification deliberately makes the wrong sampler and sidedness choices
and checks that the fixture detects them. The GPU-driven variant compares
fixed material-table pages and indirect draws against the direct renderer.

## Persistent particle simulation

The [particle simulation](particles/README.md) uses two persistent GPU
buffers and takes a snapshot without stopping subsequent simulation steps.
It tests logical versions separately from physical buffers, and uses a
dedicated readback slot with an explicit busy outcome.

## Streamed terrain

The [terrain strip](terrain/README.md) scrolls through predecoded heightfields
with two fixed GPU slots and one staging buffer. It tests upload backpressure,
partial frames and reuse after eviction without touching Poller or adding a
worker pool.

## GPU picking

The [picking probe](picking/README.md) builds and traverses a tree of bounds
on the GPU with flat buffer indices. Its versioned, asynchronous result
tests that a correct hit from an old scene cannot change the current
selection.

## Independent mesh replacement

The [mesh-page probe](mesh-pages/README.md) compares repacking, adding a page,
and reserving room in one page when a mesh grows past its old allocation.
All three preserve the old in-flight image. The test counts unchanged data
copied, geometry capacity, and indirect groups separately.

## Rust host binding

The [Rust host probe](rust-host/README.md) runs the same Faun picking program
and compute shaders through a dynamically loaded SDL interface without a C
build. Rust owns resource and fence handling; the controller still decides
whether a hit is current.

## Shared Faun GPU plan

The terrain and Rust picking probes now use [one plan](gpu-plan.fn) to
declare ordered uploads, compute passes, draws and readbacks. For example,
terrain chooses a slot and requests an upload before drawing it; picking
requests compute on a previously built tree, then readback of the answer.
The plan checks that reads have data from an import or earlier pass and
rejects read/write aliasing of the same slot within a pass.

Terrain's Faun controller now chooses uploads and evictions from adapter
completion feedback, rather than asking the adapter to make those decisions.
The picking controller emits the passes and skips busy staging; it still
decides whether an answer is current. The adapters check the actual bindings,
translate passes, and track fences. The original C picker is the comparison
path, using the same controller and shaders.

```sh
FAUN=/path/to/faun RUSTC=/path/to/rustc ./check-shared.sh
```

This is a shared contract for two workloads, not a universal executor:
each fixture still has a different host adapter, fixed kernels and
storage, one queue, and a process protocol. Slot masks are not buffer
ranges or texture subresources. The plan does not introspect shader
layout or prove what a shader touches, and it does not track physical GPU
lifetime across submits. The next stress case is a single frame containing
both streamed terrain and picking on one host, with a replaced chunk and
a readback still pending. No hardware performance or second-backend
runtime claim follows from these tests.

The [combined terrain and picking fixture](terrain/README.md#terrain-picking-on-the-same-gpu-queue)
runs both workloads against the same GPU buffer on one queue. A pick extends
the lifetime of a retired draw slot; the replacement can reuse it only
after the pick completes. The delayed result remains intact and the Faun
app rejects it. The script compares pixels and recorded GPU work against
a direct baseline using the same shaders.

Compute passes in the shared plan name a registered pipeline and preserve
ordered shader inputs separately from access masks. The
[Rust host check](rust-host/README.md#pipeline-and-binding-selection) runs an
asymmetric two-buffer shader twice to verify that reversing bindings changes
the result even with an identical dependency mask.

The [shared Rust host](rust-host/README.md#one-host-for-both-workloads) runs
both the standalone picker and the combined terrain fixture. It uses the
same decoder, compute dispatch, fence queue, and readback handling for both,
without a C build. The direct C terrain fixture stays as a comparison.

## Browser WebGPU

The [browser probe](webgpu/README.md) executes a Faun Wasm plan using
WebGPU with the SwiftShader software adapter. Its native and Wasm plans
match. Compute feeds a render pass, and independent readbacks preserve two
frames while result storage is reused. This is a second API execution
path, not a port of the full terrain or picking demo.

The [full browser terrain test](webgpu/README.md#full-terrain-and-picking)
uses the unchanged native terrain controller compiled to Wasm. The
scripted workload matches the Rust/SDL reference's three image signatures
and pick decisions. The interactive path also exercises canvas rendering
and input-driven selection without a frame loop polling for GPU work.

## Native dynamic effect

The [native-link probe](native-link/README.md) calls a Rust GPU runtime
directly from an x86-64 Linux Faun executable. Faun emits a loader import
only for programs that use the probe effect. The compiler hands a real
plan across the boundary without a process pipe or general FFI.
