# Browser WebGPU probe

Faun compiles the shared GPU planner to Wasm. A browser adapter executes
its two plans using WebGPU, with WGSL compute and render pipelines. The
script compares native Linux and Wasm plan bytes before issuing any GPU
commands. The browser shim implements only WASI stdout and exit, not an
interactive WASI host or GPU effects linked by the compiler.

```sh
FAUN=/path/to/faun CHROMIUM=/path/to/chrome-headless-shell ./check.sh
```

The harness uses Node 22+, a Chromium build with SwiftShader, both Faun
compiler targets, and a loopback-only test server. Use
`CHROME_NO_SANDBOX=1` only if the isolated test environment cannot start
Chrome's usual sandbox. No network service, JavaScript package install,
or C compiler is needed to run the probe once those executables are present.

The same two storage buffers are bound in opposite order. Compute produces
17 or 13; a draw reads that result to color a 65-by-3 texture. The probe
submits both frames reusing the GPU result and texture, then maps the
second download first. Each download retains its own value and pixels.
Texture rows occupy 512 staging bytes, even though only 260 contain pixels.
All 390 pixels are checked, and WebGPU validation must report no errors.

Verified using headless Chrome 158 with the SwiftShader fallback on Linux.
That checks a browser API and asynchronous map path, not hardware
performance, canvas presentation, or the full terrain renderer. WebGPU
does not arrive from Wasm alone; the browser host provides it. The layer
here uses registered WGSL and buffer bindings, not native GPU addresses.
