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
probe, glslang, and SPIRV-Cross on macOS. Use `--window` to try the current
window/orbit controls interactively; it shows an orbit-driven clear color,
not the imported asset yet.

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

## Next renderer slices

1. Move imported positions, UVs and indices into caller-owned GPU buffers
   via bounded uploads. Add indexed draws and a depth attachment, then get
   the existing GLB geometry on screen with the shared orbit controls.
2. Add sRGB texture uploads, mip generation, sampler bindings and per-draw
   material data. Match the existing eight-panel textured fixture and
   direct reference captures before adding more rendering features.
3. Make resize and texture replacement work with two frames outstanding.
   Verify known image samples on physical Vulkan and Metal, and measure
   CPU preparation, upload bytes, and GPU time separately. Then exercise
   instancing, a shadow pass and a post-process through the same APIs.

The design keeps SDL, the C ABI and raw GPU handles on the host side.
Faun owns the scene, validates asset data, chooses passes, and decides when
to retry or retire resources. No general FFI or new shader language is
needed for this goal.
