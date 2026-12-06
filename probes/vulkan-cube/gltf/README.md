# Small glTF viewer

Open an embedded glTF 2.0 binary (`.glb`). Orbit with the arrow keys,
zoom with `+` and `-`, reset with Home, and close with Esc.

```sh
curl -fL https://raw.githubusercontent.com/KhronosGroup/glTF-Sample-Assets/5bad5aaa0bbb5d0f9cdc934e626f27d0df1e79b8/Models/TextureSettingsTest/glTF-Binary/TextureSettingsTest.glb -o /tmp/TextureSettingsTest.glb
FAUN=/path/to/faun ./run.sh /tmp/TextureSettingsTest.glb --window
FAUN=/path/to/faun python3 verify.py /tmp/TextureSettingsTest.glb
```

Requires Faun, SDL 3.2+ development files, a C compiler, `pkg-config`, and
`glslangValidator`. Verification also needs Python. The Khronos
[Texture Settings Test](https://github.com/KhronosGroup/glTF-Sample-Assets/tree/main/Models/TextureSettingsTest)
is by Ed Mackey / Analytical Graphics Inc., licensed CC BY 4.0. The asset is
not vendored.

Faun parses GLB and JSON, decodes PNGs, checks accessors and indices, flattens
node transforms, and sends a normalized scene to the SDL adapter. The
adapter uploads images and indexed meshes once, and binds the sampler,
base color, and one- or two-sided pipeline for each batch. Faun also owns
orbit input; shaders render the scene with a depth buffer. No GPU addresses
cross into Faun. This is a scene-loading and rendering probe, not a public
glTF API.

## What passed

The fixture has 10 indexed batches, three imported textures, and separate
cases for winding and the three wrap modes. On Linux software Vulkan, all
eight test panels show their expected green results. Intentionally flipping
sidedness and forcing repeat on every sampler turns six panels red. Reversing
the node draw order leaves the front image byte-identical. Orbit changes
the image, and the on-screen front and orbit matched their captures.

On the same cloud machine, five repeated native release compiler runs
took a median of 1.44 seconds to build the importer. The compiled importer
decoded and packed this 42 KiB fixture in a median of 23 ms, writing about
2.3 MB of decoded scene data. This is CPU import and transport, not a GPU
benchmark. The WASI importer produced the same bytes as native Linux. The default
AArch64 importer build hits an out-of-range 14-bit branch assertion;
`--small` builds, so the macOS launcher uses it for the importer. Metal
shaders can be generated, but Metal runtime is unverified.

## Deliberate limits

The subset covers an embedded buffer, embedded PNGs, indexed triangles
with binary32 positions and optional texture coordinates, matrix or
translation nodes, and opaque base-color painting. It does not do lighting,
skinning, animation, compressed geometry, extension codecs, external
resources, or a complete glTF validator. Use small local fixtures. The
experiment uses one upload buffer per mesh stream and one indexed draw per
primitive. Real scenes may need fewer transfers and fewer material binds;
this fixture does not establish when that pays off.

## GPU-driven variant

```sh
FAUN=/path/to/faun ./run.sh /tmp/TextureSettingsTest.glb --window gpu
```

The same Faun scene can use a packed vertex/index buffer and a compute pass
that writes indexed draw commands. It conservatively culls primitive bounds
in clip space. A clipped primitive gets an instance count of zero. The
render pass consumes those commands without a CPU readback or wait between
passes. Scripted captures read back the commands **after** rendering to
verify what actually got culled.

Vertices carry material IDs. A paged table holds textures, samplers and
factors, so the shader can choose among 16 prebound materials per table.
The adapter groups opaque primitives by material-table page and culling
state. It deliberately changes submission order, so this path is not a
substitute for ordered or blended draws. Both shader paths use explicit
texture gradients; the table path computes them before switching between
samplers, so mip selection is not dependent on divergent control flow.

On Linux software Vulkan the front, orbit, and zoom renders match the
direct path byte for byte:

| Primitives | Materials | Direct calls | Indirect calls | At zoom |
| ---------: | --------: | -----------: | -------------: | ------: |
|         10 |        11 |           10 |              2 | 9 of 10 |
|         17 |        18 |           17 |              3 | 9 of 17 |

These are adapter calls, not hardware draw counts or frame timings.
The commands still occupy fixed slots; the CPU records each table/raster
group even if compute culls the whole group. Crossing the 16-slot table
boundary adds a group. This is the next API limit: an indirect draw changes
geometry and instance counts, not the bound resource table or raster state.
A low-level API can make that boundary explicit and let Faun libraries
choose how to group draws. A more open native descriptor table would
relax the material split, not make every pipeline state interchangeable.
