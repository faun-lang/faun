# Native Faun GPU effect

This experiment removes the process pipe for one GPU operation. The x86-64
Linux compiler lowers a single Linux host effect, `nogfx_probe!`, to an
in-process System V call. The ELF loader resolves the symbol from a Rust
runtime next to the application. The effect is not a general foreign
function interface and is not intended as a public standard-library API.

```sh
FAUN=/path/to/this/checkout/target/debug/faun ./check.sh
```

Requires a glibc x86-64 Linux host with the standard
`/lib64/ld-linux-x86-64.so.2` interpreter path, Rust, a system linker,
`readelf`, `glslangValidator`, SDL3 and a Vulkan implementation. A build
of the Faun compiler from source can have its own C toolchain
requirements. The Rust runtime is built with the ELF linker directly;
Faun emits the actual application with no linker or C compiler on PATH.

Faun makes two real compute/readback plans through the shared planner.
The adapter receives a pointer and length valid only for the duration of
the call, with no Faun heap layout or pointer exposed to application code.
The existing target lowering for passing byte lists to host operations
keeps the buffer alive across the call. The Rust runtime embeds the
shader bytes, uses SDL and Vulkan in the same process, and returns 17
and 13 for reversed bindings. Passing no argument tests the alternate
plan order; an empty packet must report failure. The host call is
synchronous here, so this probe does not establish an asynchronous native
graphics API.

The harness checks the dynamic dependency and symbol relocation, then
runs the Faun executable itself with no runner. Removing the companion
library must cause a loader error. A normal program retains the old
loader-free ELF path. This demonstrates native linking on Linux software
Vulkan; the Faun compiler's Mach-O output, Metal integration, and native
resource handles are not part of this probe.
