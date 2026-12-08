#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
[[ $(uname -s)/$(uname -m) == Linux/x86_64 ]] || {
  echo 'The dynamic-effect probe currently targets glibc x86-64 Linux.' >&2
  exit 2
}
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
rustc=$(command -v "${RUSTC:-rustc}")
ld=$(command -v "${LD:-ld}")
faun=$(command -v "${FAUN:-faun}")
system=${SYSTEM_LIBDIR:-/usr/lib/x86_64-linux-gnu}
unwind=${UNWIND_LIBDIR:-}
if [[ -z $unwind ]]; then
  for lib in /usr/lib/gcc/x86_64-linux-gnu/*/libgcc_s.so; do
    if [[ -f $lib ]]; then unwind=${lib%/*}; break; fi
  done
fi
[[ -f $unwind/libgcc_s.so ]] || {
  echo 'Set UNWIND_LIBDIR to the directory containing the libgcc_s linker library.' >&2
  exit 2
}

for shader in fill mix; do
  "${GLSLANG:-glslangValidator}" -V "../rust-host/$shader.comp" -o "$build/$shader.spv"
done
# The source contains both the process adapter and this optional library
# entry. Link with ld directly; no C compiler is on the subprocess path.
FAUN_NOGFX_SHADER_DIR="$build" PATH=/nonexistent "$rustc" --edition=2021 -O \
  --crate-type cdylib --crate-name faun_nogfx --cfg faun_native_import -A dead_code \
  -C linker="$ld" -C linker-flavor=ld -L "$system" -L "$unwind" \
  -C link-arg=-soname=libfaun_nogfx.so ../rust-host/main.rs -o "$build/libfaun_nogfx.so"

# Shaders are embedded in the runtime. The Faun build needs only the compiler.
rm "$build/fill.spv" "$build/mix.spv"
PATH=/nonexistent "$faun" build mix.fn -o "$build/picker"
readelf -d "$build/picker" | grep -F 'Shared library: [libfaun_nogfx.so]'
readelf -W --use-dynamic --relocs "$build/picker" | grep -F faun_nogfx_submit_probe

actual=$(PATH=/nonexistent "$build/picker" swap)
[[ $actual == '17 13' ]] || { echo "Unexpected GPU output: $actual" >&2; exit 1; }
[[ $(PATH=/nonexistent "$build/picker") == '17 17' ]]
printf 'Native Faun received GPU results: %s\n' "$actual"

# The helper lives beside the binary. Its absence must surface as a loader
# failure, not be hidden by a CPU fallback or an external runner.
mv "$build/libfaun_nogfx.so" "$build/hidden.so"
if "$build/picker" >"$build/no-library.log" 2>&1; then
  echo 'Imported program unexpectedly ran without its runtime.' >&2
  exit 1
fi
grep -F libfaun_nogfx.so "$build/no-library.log"

cat > "$build/plain.fn" <<'FAUN'
package {}
main!(host) -> host.exit!(0)
FAUN
PATH=/nonexistent "$faun" build "$build/plain.fn" -o "$build/plain"
if readelf -W -l "$build/plain" | grep -q INTERP; then
  echo 'A regular Faun binary should not need an ELF interpreter.' >&2
  exit 1
fi
PATH=/nonexistent "$build/plain"
echo "Regular Faun binary ran without the dynamic loader or graphics library."

# A Host parameter gives access to the adapter, not permission to call it
# from a pure definition. Check this at the same source boundary apps use.
cat > "$build/pure.fn" <<'FAUN'
package {}
import std.host {Host}
not_an_effect : Host -> U64
not_an_effect(host) -> host.nogfx_probe!([1])
main!(host) -> host.exit!(0)
FAUN
if PATH=/nonexistent "$faun" check "$build/pure.fn" >"$build/pure.log" 2>&1; then
  echo 'A pure definition unexpectedly called the graphics effect.' >&2
  exit 1
fi
grep -F 'cannot call the effect `nogfx_probe!`' "$build/pure.log"
