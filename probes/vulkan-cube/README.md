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
