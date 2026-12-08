#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
rustc=$(command -v "${RUSTC:-rustc}")
ld=$(command -v "${LD:-ld}")
system=${SYSTEM_LIBDIR:-/usr/lib/x86_64-linux-gnu}
loader=${ELF_LOADER:-/lib64/ld-linux-x86-64.so.2}
unwind=${UNWIND_LIBDIR:-}
if [[ -z $unwind ]]; then
  for lib in /usr/lib/gcc/x86_64-linux-gnu/*/libgcc_s.so; do
    if [[ -f $lib ]]; then unwind=${lib%/*}; break; fi
  done
fi
if [[ ! -f $system/Scrt1.o || ! -f $unwind/libgcc_s.so ]]; then
  echo "Need x86-64 glibc startup files and the system libgcc_s linker library." >&2
  exit 1
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for shader in ../picking/build.comp ../picking/query.comp fill.comp mix.comp; do
  "${GLSLANG:-glslangValidator}" -V "$shader" -o "$build/${shader##*/}.spv"
done
"${FAUN:-faun}" build ../picking/picking.fn -o "$build/controller"

# Pass an absolute linker path and remove all compilers from the subprocess PATH.
link=(
  -C linker="$ld" -C linker-flavor=ld
  -L "$system" -L "$unwind" -C link-arg="--dynamic-linker=$loader"
  -C link-arg="$system/Scrt1.o"
)
PATH=/nonexistent "$rustc" --edition=2021 -D warnings --test "${link[@]}" graph.rs -o "$build/graph-tests"
PATH=/nonexistent "$build/graph-tests"
PATH=/nonexistent "$rustc" --edition=2021 -D warnings -O "${link[@]}" main.rs -o "$build/host"
if readelf -d "$build/host" | grep NEEDED | grep -qi SDL; then
  echo "SDL is unexpectedly a link-time dependency." >&2
  exit 1
fi
PATH=/nonexistent "$build/host" "$build/" "$build/controller"
