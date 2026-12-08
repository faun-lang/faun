# Windowed glTF as a graphics API test

The target is a single native Faun application that loads a textured GLB,
orbits it, and draws it through the same public renderer API on Linux Vulkan
and Apple Silicon Metal. The existing process-based viewer is the visual
reference, not the API we intend to expose. A game is not required.

## First slice

```sh
./probes/vulkan-cube/native-link/check-window.sh --test /path/to/TextureSettingsTest.glb
```

Use an active desktop display, or Xvfb on Linux. Omit the asset path for
the SDL frame and GPU mesh tests on their own. The script installs
nothing. It needs the same native SDL and Rust toolchain as the terrain
probe, glslang, and SPIRV-Cross on macOS. Use `--window` without an asset to try the basic window and orbit controls
with an orbit-driven clear color. With an asset, it runs the geometry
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

With an asset path, `--window` now opens the native **untextured** geometry
viewer. Orbit with the arrow keys, zoom with +/- and reset with Home.
`--test FILE.glb` runs the original window and mesh smokes, a depth-order
fixture, and the GLB scene with orbit and resize. Without an asset, the
original window/mesh modes remain available.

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

## Next renderer slices

1. Add sRGB texture uploads, mip generation, sampler bindings and per-draw
   material data. Match the existing eight-panel textured fixture and
   direct reference captures before adding more rendering features.
2. Exercise texture replacement with two frames outstanding. Verify known
   image samples on physical Vulkan and Metal, and measure CPU preparation,
   upload bytes, and GPU time separately. Then exercise instancing, a
   shadow pass and a post-process through the same APIs.

The design keeps SDL, the C ABI and raw GPU handles on the host side.
Faun owns the scene, validates asset data, chooses passes, and decides when
to retry or retire resources. No general FFI or new shader language is
needed for this goal.
