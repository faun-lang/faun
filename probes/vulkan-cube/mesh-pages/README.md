# Independent mesh replacement

Three meshes share one pipeline, material setup, and index format. Replace
the middle mesh B with a larger one while an old draw still uses it. Faun
generates the vertex and index data; the probe adapter records the uploads
and draws. The two neighboring meshes are unchanged.

```sh
FAUN=/path/to/faun ./run.sh
faun test meshes.fn
```

Requires Faun, SDL 3.2+ development files, a C compiler, `pkg-config`, and
`glslangValidator`. The Metal branch uses `spirv-cross`. Tested headless on
Linux software Vulkan; Apple Silicon and WASI controller artifacts build
and the shaders translate to MSL. Metal runtime was not tested.

## Three allocation choices

| Layout                         | Unchanged bytes recopied | Peak geometry bytes | Indirect groups |
| ------------------------------ | -----------------------: | ------------------: | --------------: |
| Packed rebuild                 |                       88 |                 340 |               1 |
| New page for B                 |                        0 |                 252 |               2 |
| Reserved tail in original page |                        0 |                 252 |               1 |

The original packed page contains 132 bytes, including 44 for B. The
replacement B needs 120 bytes. A rebuild retains the old 132-byte page
until the old draw finishes and uploads a new 208-byte page. The new-page
path retains the old 44-byte B range and puts the replacement on its own
page. The reserved-tail path makes room for those extra 120 bytes up
front, even before the replacement is needed. The byte counts are buffer
payload and capacity for each layout in isolation, not measurements of
driver allocations, command buffers, staging storage, or GPU speed.

One ordinary indexed-indirect command can offset into the currently bound
vertex/index pair; it cannot switch that pair. The new-page layout has two
groups even though pipeline and material state are identical. Reserving
space keeps one group when the replacement fits. Page grouping here is
for an opaque scene with disjoint mesh footprints; it is not permission
to reorder arbitrary transparent draws.

## Verification

Offscreen direct captures are the reference. Both packed and paged
indirect draws match them byte for byte. The old draw remained pending on
software Vulkan even after queuing the new draws. Replacing B rejects
its old generation for new lookup; the already submitted draw still
renders the old shape. Once that submission finishes, the test
overwrites the retired slice and confirms that the new image is unchanged.
The reserved-tail variant also matches old and new images.

A logical mesh name and its physical draw range serve different purposes.
Keep the public mesh reference stable only for its generation and let
the storage owner retain old ranges while submits use them. The caller
can choose reserve space, page grouping, or compaction without exposing
GPU pointers. This bounded example does not measure a long-running
allocator, fragmentation, or native device-generated bindings. It is
enough to test the storage decision without changing Poller.
