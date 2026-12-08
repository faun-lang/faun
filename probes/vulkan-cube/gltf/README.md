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
