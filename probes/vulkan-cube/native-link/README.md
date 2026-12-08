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
loader-free ELF path. This demonstrates native linking on Linux software Vulkan. The
Apple Silicon variant below shares the plan but not the loader. Neither
probe adds native Faun resource handles.

## Apple Silicon

```sh
./check-metal.sh
```

This uses the same `mix.fn` on a native Apple Silicon Mac. It needs Rust,
the Xcode Command Line Tools, and SDL3 (`brew install sdl3 pkgconf` if
missing). It does not install packages. Set `FAUN` to skip building the
compiler, or `FAUN_NOGFX_SDL_DYLIB` to select an absolute SDL library path.

The Mach-O emitter adds one eager, two-level dyld binding in writable
data for `_faun_nogfx_submit_probe`, from an executable-relative dylib.
Ordinary images do not gain this dependency. The call uses x0/x1 for the
borrowed span and x0 for its answer. The compiler accounts for caller-saved
registers and supplies an aligned Darwin frame record at the boundary.
The MSL shaders use SDL's documented uniform/read/write binding order.

The harness checks loading and the calling convention separately with a
small library that validates the borrowed bytes and clobbers volatile
registers. It then switches to the Rust/SDL/Metal library and checks the
same GPU results as Linux. Both execute from an unrelated working
directory. The graphics-free loader check can also run alone:
`FAUN=/abs/path/to/faun ./check-darwin-abi.sh`.

Linux checks validated the Mach-O entry, bind table, instructions, and
signature page hashes, and cross-compiled the Rust adapter to an arm64
Darwin object. That is not dyld or Metal runtime evidence.
