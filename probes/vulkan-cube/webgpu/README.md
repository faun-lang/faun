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

## Full terrain and picking

The same `../terrain/terrain.fn` used by the native adapters runs as Wasm
inside a browser worker. The temporary WASI transport uses a shared inbox
for synchronous reads in that worker, leaving the page free to submit GPU
work. The local server supplies the isolation headers required for shared
memory. The browser adapter translates the existing command plan and
tracks submissions; Faun still chooses slot retirement, upload admission,
draw bindings, and which answer is current. The plan and controller are
not rewritten in JavaScript.

```sh
FAUN=/path/to/faun CHROMIUM=/path/to/chrome-headless-shell ./check-terrain.sh
```

The first run compares the old, partial, and settled terrain frames. A
pick keeps its chunk's GPU buffer in use after the last draw of that chunk.
The app can draw the partial frame, but cannot overwrite the retired slot
until that pick completes. After the replacement upload completes, the
old staging result still says height 143 and Faun rejects it; the new
pick of height 83 is accepted. All 3,072 tile-center samples passed.

The second run presents to a WebGPU canvas. It checks pixels copied from
the canvas texture and sends click, scroll, and click events through the
same controller. The page wakes on input or submitted GPU work completing;
it does not run a continuous animation loop to poll for pick results.
The test uses software Vulkan compositing flags for the headless browser
so the software adapter can share the presentation texture. This is
not a Windows, macOS, mobile-browser, or GPU performance result.

To compare the scripted browser frame with the Rust/SDL Vulkan reference,
run `./check-parity.sh` with the same variables and a Rust toolchain in
`RUSTC`. It checks the three image signatures, both pick decisions, and
matching work counts: eight submissions, eight copies, seven input buffer
bindings, and six scripted fence checkpoints in this fixture. It does not
compare timings or count WebGPU binding-object creation as GPU work.
