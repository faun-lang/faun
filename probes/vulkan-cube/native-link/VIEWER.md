# Windowed glTF as a graphics API test

The target is a single native Faun application that loads a textured GLB,
orbits it, and draws it through the same public renderer API on Linux Vulkan
and Apple Silicon Metal. The existing process-based viewer is the visual
reference, not the API we intend to expose. A game is not required.

## First slice

```sh
./probes/vulkan-cube/native-link/check-window.sh --test /path/to/TextureSettingsTest.glb
```

Get the pinned fixture using the [glTF probe instructions](../gltf/README.md).
Use an active desktop display, or Xvfb on Linux. Omit the asset path for
the SDL frame and GPU mesh tests on their own. The script installs
nothing. It needs the same native SDL and Rust toolchain as the terrain
probe, glslang, and SPIRV-Cross on macOS. Use `--window` without an asset to try the basic window and orbit controls
with an orbit-driven clear color. With an asset, it runs the textured
viewer described below.

- `window.fn` exposes effects for window lifetime, events and pixel extent,
  frame submission and collection, and a first caller-supplied shader and
  vertex buffer path. A submission can defer instead of blocking for the
  swapchain. At most two submissions are outstanding; closing defers until
  their fences have been collected. High-DPI windows report pixel sizes.
- The window smoke uses the existing glTF camera rules, exercises two frames
  in flight, rejection of a third, a resize, hide/show, input and safe close.
  It uses no controller process or hidden waits during normal submission.
- The mesh smoke creates a public pipeline from shader bytes, uploads
  packed float3 positions, and presents a triangle. Retiring a mesh while
  it is referenced by an unfinished submission defers; once retired its
  handle is rejected. Mesh and pipeline handles are scoped to a window
  generation, with no ID reuse within that generation. This is a bounded
  prototype, not arbitrary vertex layouts or shader reflection.
- The window application can call the same validated GLB importer as the
  reference executable and produce the scene packet in-process. The host
  does not parse glTF or contain the scene layout. The imported packet is
  not used for drawing in this slice; the triangle is a separate test.

Verified on X11 with software Vulkan: the window and mesh tests passed,
the Khronos fixture imported, and sampling the presented X11 image
confirmed the triangle was visible. The Apple Silicon Faun executable
and adapter object can be cross-built; that is not window or GPU runtime
verification on macOS. The earlier native Metal terrain test was a
different, headless path.

## Second slice: indexed glTF and depth

The indexed geometry smoke draws the GLB scene untextured, with an
overlapping-triangle depth fixture, orbit, and resize. It still runs in
`--test FILE.glb` before the textured viewer.

Faun reuses the checked scene traversal, keeps transformed positions and
u16 indices, computes scene bounds and camera uniforms, and chooses the GPU
batches. The host checks packed vertices and indices, uploads both in one
fenced submission per mesh, and accepts a bounded list of indexed meshes
for a depth-tested pass. It knows nothing about glTF or the camera layout.
It owns a depth target per in-flight slot, sizes it from the acquired
swapchain texture, and replaces a target only after its prior fence is
collected. The same mesh handle still covers both GPU buffers and defers
retirement while either can be referenced.

On X11/software Vulkan, Khronos Texture Settings Test uploaded and
presented all ten indexed batches. Sampling the presented pixels confirmed
different front/orbit/resize images and identical near-triangle coverage
when overlapping triangles were submitted in opposite orders. The normal
resize test requested a resize with two frames still logically outstanding
and confirmed that a third submission deferred, and that the next acquired
frame used the resized extent. The arm64 Mac executable, host object, and
MSL shaders build; this window/geometry path is not yet hardware-tested on
Metal.

## Third slice: textures and materials

```sh
./probes/vulkan-cube/native-link/check-window.sh --window /path/to/TextureSettingsTest.glb
```

Arrow keys orbit, +/- zoom, Home resets, and Escape closes. The asset subset
is opaque, indexed triangle GLBs with embedded PNG base color and
`TEXCOORD_0`. This path applies base-color factors and double-sided settings;
it is not a lit PBR renderer and does not support alpha modes, normal maps,
or arbitrary vertex layouts. Faun still owns GLB import, camera, material
selection and draw order. Rust sees positions/UVs, indices, shader bytes,
RGBA8 sRGB pixels, sampler settings, and uniform bytes, not glTF.

Upload handles are distinct from drawable texture handles. Faun appends
bounded slices of RGBA8 pixels; the host submits one copy (plus mip
generation where requested) only when the full image is present. Finish
returns a fence serial or defers without discarding staging. A draw can
reference an already-submitted upload on the same GPU queue without a CPU
wait. Retiring a texture defers until its last referencing submission is
collected. Texture slots can be reused, but their identifying tokens cannot.
Current probe limits: 16 draws/meshes, 32 live or staged textures, 32
sampler handles per window,
1024×1024 per image, 8 MiB of concurrent CPU texture staging, and calls
bounded by the existing 32 KiB native effect. Large assets and parallel,
reusable staging are not covered.

On X11/software Vulkan, the actual 800×720 presented frame matched the
original renderer pixel for pixel. All eight fixture panels passed, six
turned red with deliberately incorrect wrap/culling, and reversing draw
order left the frame unchanged. The smoke also checks incomplete, oversized
and cancelled uploads, resize with two uncollected frames, and rejection
of a retired texture handle. To repeat the pixel comparison on X11 or Xvfb,
with ImageMagick's `import` and `convert` available:

```sh
python3 -B probes/vulkan-cube/native-link/verify-textured.py /path/to/TextureSettingsTest.glb
```

The Apple Silicon executable and Rust object cross-build and the shaders
translate to Metal. The windowed path still needs a physical Metal run.

## Fourth slice: live texture reload

```sh
./probes/vulkan-cube/native-link/check-window.sh --window model.glb replacement.png
```

Press **R** to reread the replacement PNG and update every draw that
shares the first base-color image used by a draw (not the fallback white
texture). The file can change size. The current scene remains drawable
while a replacement is staged; a bad file or failed upload leaves the
current binding alone. After a successful upload submission, Faun binds
the new texture and retires the old one only after its last frame fence
is collected. **R** is ignored while a replacement or its retirement is
pending. This is manual reload, not filesystem watching. The PNG directory
must be writable: the launcher puts the viewer's temporary shader and GLB
files beneath it to stay within Faun's file-access boundary. The replacement
PNG itself is not copied or changed.

The test harness uses the same native draw path with a test-only
offscreen target and three independent, fenced readbacks. It submits
two red draws, switches the binding while both are still uncollected,
collects only the first fence, then submits blue from a larger mipmapped
texture. The old texture still cannot retire until the second fence is
collected. Finally it reads red/red/blue from the three snapshots. A
failed replacement leaves the next draw red. A further 64 successful
replacements exceed the 32-slot table, with stale draw and retire
requests rejected after slots are reused. No device-wide wait is used
to replace or retire a texture. This test runs with `--test` even
without a GLB fixture.

## Fifth slice: indexed instancing

```sh
./probes/vulkan-cube/native-link/check-window.sh --grid /path/to/TextureSettingsTest.glb
./probes/vulkan-cube/native-link/check-window.sh --instances
```

`--grid` renders a 4×4 grid of the loaded glTF, with the normal orbit,
zoom, and reset controls. Each indexed mesh/material batch gets one draw
and shares the same instance stream. The fixture has ten such batches,
so 16 copies submit ten indexed draws for 160 mesh instances. This is
viewer-generated instancing, not support for importing
`EXT_mesh_gpu_instancing` or automatic batching of glTF nodes.

The reusable API uploads an immutable stream of three affine transform
rows and a linear RGBA tint per instance (64 bytes). Uploads are chunked
across the existing native effect limit but submitted as one GPU copy.
Each draw selects a checked first/count range; the host binds the offset
in a separate per-instance vertex stream, retaining it through the
last referencing fence. Retired handles cannot address reused slots.
The current bounds are 16 streams, 16,384 instances per stream and
2 MiB of concurrent CPU staging. The viewer uses positive transforms;
callers using mirrored transforms must account for reversed winding
when selecting a culling pipeline.

On software Vulkan, one 16-instance draw matched 16 separate
single-instance draws byte for byte. The test rejects out-of-range
draws and incomplete or invalid uploads, and confirms retirement cannot
invalidate either of two uncollected frames. The standalone window
presents a 100×100 grid in one SDL indexed draw; the X11 verifier checks
all 10,000 tile centers for their expected position and tint. These are
draw counts and correctness tests, not GPU timing.

```sh
python3 -B probes/vulkan-cube/native-link/verify-instances.py
```

Use X11 or Xvfb (at least 800×800) with ImageMagick's `import` for this
pixel verifier. Physical Metal testing remains postponed.

## Sixth slice: shadow maps

From the root of the updated `spike/nogfx` checkout:

```sh
./probes/vulkan-cube/native-link/check-window.sh --shadow
```

It opens a real window with two colored boxes casting shadows on a backdrop.
No asset download is needed. **Space** moves the light, **S** toggles the
shadow for comparison, the arrows orbit, **+/-** zoom, **Home** resets the
camera, and **Escape** closes. Pass a supported GLB after `--shadow` to use the
same two-pass renderer with an imported model. For that mode the model casts
shadows on itself; the demo backdrop is not added.

On Apple Silicon, use Xcode Command Line Tools, the repository's Rust
toolchain, and the SDL and shader tools:

```sh
brew install sdl3 pkgconf glslang spirv-cross
```

The launcher builds Faun if needed, compiles the shaders to MSL, and opens
an SDL Metal window. At commit `099968f` the demo opened on a physical
Apple Silicon Mac and `--test-shadow` matched the Vulkan pixel samples
with Metal API validation enabled. The rebased compiler cross-build
is a separate check, not a new physical Metal run.

Faun supplies a typed depth producer with its own pipeline, mesh list and
light view, and supplies the color draws and camera view in the same call.
A shadow pipeline cannot be passed to ordinary textured draws. The sampled
attachment never escapes the frame, so there is no independent consumer
call that could read an old or not-yet-written shadow map. The adapter
preflights both pass lists, stores the light-camera depth, ends that pass,
then binds base color at slot 0 and sampled depth at slot 1. There is no CPU
readback or wait between passes. Each of the two frame slots owns a fixed
1024×1024 D16 depth map, separate from swapchain-sized camera depth; the
frame fence protects the map and its caster meshes. SDL is queried for
combined sampler and depth-target support.

This is one directional, hard-edged shadow, not a full lighting model. The
probe uses one depth comparison with a fixed bias, opaque textured meshes,
and no shadowed instancing yet.

```sh
./probes/vulkan-cube/native-link/check-window.sh --test-shadow
```

On software Vulkan, the off-center caster darkened the expected pixel
for each of two light directions while the opposite and vertically
mirrored pixels stayed lit. The test used two distinct shadow attachments
with both frames uncollected, checked third-frame backpressure and a
producer-only caster's retirement fence, and rejected its stale handle.
The built-in demo and imported GLB were also verified in the actual
X11 window, including orbit, light movement and the shadow toggle.

## Next renderer slices

1. Pass an offscreen color attachment into a full-screen post-process.
2. Batch physical Vulkan and Metal checks and measure CPU preparation
   and GPU work separately.

The design keeps SDL, the C ABI and raw GPU handles on the host side.
Faun owns the scene, validates asset data, chooses passes, and decides when
to retry or retire resources. No general FFI or new shader language is
needed for this goal.
