# GPU picking with buffer indices

Click a rectangle to select it. Space shifts the scene and clears the
selection; Escape quits. This is 2D point picking among 64 overlapping
rectangles, not general ray tracing. Where two overlap, the frontmost
rectangle wins.

```sh
FAUN=/path/to/faun ./run.sh --window
FAUN=/path/to/faun ./run.sh --test
faun test picking.fn
```

Requires Faun, SDL 3.2+ development files, a C compiler, `pkg-config`, and
`glslangValidator`. The Metal path uses `spirv-cross`. Verified on Linux
software Vulkan, both in a window and offscreen. Apple Silicon and WASI
controller builds, SPIR-V validation, and MSL translation passed. Metal and
browser graphics were not run.

## Build, query, read back

The GPU builds bounds for a fixed 64-leaf binary tree. One workgroup builds
the leaves and merges the bounds up to the root. A flat 2 KiB storage buffer
holds the tree. Node `i` has children `2i` and `2i + 1`; there are no shader
pointers or per-node allocations. Drawing reads the same leaf bounds the
query uses. The builder assumes the objects stay near their fixed positions;
it does not sort geometry or build a general-purpose tree.

A query traverses the tree with a stack bounded by its depth. The adapter
submits build, query, draw and copy on the same queue, and polls the copy's
fence without waiting in the frame loop. Only 16 bytes come back: scene
revision, ticket, hit or miss, and a diagnostic node count. The readback
slot reports busy until collected. The tree can be rebuilt in place after
the old query in queue order because the result lives in separate storage.

Faun accepts a result only if its scene revision and ticket still match.
The fence says that the bytes are ready, not that they still answer the
app's question. In this demo a newer click is not issued while the only
readback slot is occupied. The pure controller also rejects results from a
superseded ticket in the same revision.

The [Rust host variant](../rust-host/README.md) also consumes the shared
Faun GPU plan. The controller emits the compute and readback operations
explicitly, and skips a query when the host reports an occupied slot. The
original C windowed variant remains the reference fixture.

## What the test proves

- The GPU answers 256 points across two revisions exactly like a CPU scan:
  192 hits and 64 misses, including overlapping rectangles and edges.
- The GPU visited 11.9 bounding boxes on average, at most 13, versus 64
  object tests for the full scan. These counts are not timings; a direct
  GPU scan could be faster at this size.
- A second readback reports busy, the app submits the next scene before
  collecting, and Faun ignores the old scene's otherwise correct hit.
  Extra raster work helps make an unsignaled fence observable on software
  Vulkan. In the window, clicking highlights the front rectangle and
  changing the scene clears it.

Buffer indices are sufficient for this one-allocation tree. The harder
case is a scene with independently allocated, variable-sized meshes and
incremental updates. That is where indexing a packed arena could add
repacking or indirection, and where a comparison with GPU addresses would
be useful. This probe does not yet justify them. No Poller, threading, or
compiler changes are needed.
