# Rust host binding probe

One Rust host runs the Faun picking controller and the streamed terrain
with picking. It loads `libSDL3.so.0` at runtime and calls its GPU
interface. SDL uses Vulkan for this test. This is a headless Linux x86-64
probe, not a new Faun host target or a replacement for the windowed examples.

```sh
RUSTC=/path/to/rustc FAUN=/path/to/faun ./run.sh both
```

The harness needs Rust, a native ELF linker, glibc development startup
files, the `libgcc_s` linker library, prebuilt SDL 3.2+ and a Vulkan driver,
and a prebuilt `glslangValidator`. It invokes `ld` directly, with no C
compiler or C headers in the build. The Rust compiler's subprocess path
and the host's runtime path exclude system compiler binaries. The resulting
executable has no link-time SDL dependency. This does not remove libc,
the C ABI, the Vulkan loader, or Rust from the development build.

## Keep policy out of the binding

The binding resolves foreign symbols, checks matching scene buffers,
executes the shared Faun GPU plan, reports staging occupancy, and holds
the download until its own fence completes. Faun emits the explicit build
and query/readback passes, and omits the query if staging is occupied. It returns the original scene and ticket;
it does not decide whether the answer should change selection. The existing
Faun controller owns that decision. A query for a missing build is rejected
rather than silently inserting a build; an occupied slot returns busy.

On Linux software Vulkan all 256 query results matched the CPU reference,
as in the C variant (192 hits and 64 misses; 13 maximum node visits).
After a new build was submitted, the old hit remained valid for its old
scene and Faun ignored it. No device-wide wait takes place until teardown.
There is no native in-process Faun linkage yet; the two programs still
talk over the existing fixture protocol. No real GPU timing or Metal,
Windows, or browser implementation is implied.

For eventual toolchain integration, Rust can host ABI and resource
bookkeeping behind target effects. The compiler need only lower calls and
supply the appropriate prebuilt runtime, not absorb the engine's allocation
or scheduling decisions. This probe removes the C build from one
execution path. It does not replace the SDL ABI with direct per-platform
bindings or demonstrate that Faun's own linker can link those effects.

## Pipeline and binding selection

The Faun plan names a registered compute pipeline and the ordered list of
shader inputs in addition to its read/write masks. The masks describe
dependencies, not binding positions. The Rust adapter decodes the plan,
looks up the registered shader, checks binding count and initialized buffer
sizes, and uses the specified order directly. Workgroup sizes and minimum
buffer sizes are registered with the known shaders, not inferred or trusted
from the packet. The terrain adapter consumes the same compute encoding.

The test first fills two buffers with 3 and 7, then computes
`left + 2 * right`. Reversing the two slots yields 17 and 13 with the same
access mask. Negative tests reject uninitialized reads, unknown pipelines,
undersized output buffers, and binding lists that disagree with the mask.
The 256 picking checks still run against the original CPU reference.

This probe has a small fixed shader registry. It does not yet specify
shader reflection, typed uniform layouts, texture bindings, a fully
general dispatch, or an arbitrary render-pipeline or attachment layout.

## One host for both workloads

`./run.sh both` builds one Rust executable and runs both unmodified Faun
controllers. They use the same dynamic SDL loader, plan decoder, registered
compute dispatch, fence queue and download custody. Terrain adds a fixed
color target and graphics pipeline to that executor. The adapter rejects
uploading into a terrain slot still retained by a pick, even after its last
draw completed. Faun still chooses uploads, evictions, draw inputs, and
whether a readback result is stale.

```sh
RUSTC=/path/to/rustc FAUN=/path/to/faun ./check-host.sh
```

The comparison script also runs the direct C reference, so **that script**
needs a C compiler. The Rust host build and run do not. The two backends
matched all three terrain image signatures and the same 3,072 sampled
colors, stale/current pick decisions, eight submissions, eight copies,
seven input buffer bindings, and six scripted fence checkpoints. No
device-wide wait occurs before teardown. The standalone Rust picking path
still matches all 256 reference queries and the binding-order test.

This migrates the host, not linking: the Faun controller still sends a
process protocol, and parts of the terrain scene are fixture-specific
rather than a general executor for arbitrary render targets. Headless
software Vulkan proves those semantics, not hardware performance or a
second backend.
