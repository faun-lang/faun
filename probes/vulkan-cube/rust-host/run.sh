#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
case "${1:-picking}" in
  picking) modes=(picking);;
  terrain) modes=(terrain);;
  both) modes=(terrain picking);;
  *) echo "Usage: $0 [picking|terrain|both]" >&2; exit 2;;
esac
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
for mode in "${modes[@]}"; do
  if [[ $mode == terrain ]]; then
    shaders=(../terrain/terrain.vert ../terrain/terrain.frag ../terrain/terrain.comp)
  else
    shaders=(../picking/build.comp ../picking/query.comp fill.comp mix.comp)
  fi
  for shader in "${shaders[@]}"; do
    "${GLSLANG:-glslangValidator}" -V "$shader" -o "$build/${shader##*/}.spv"
  done
  "${FAUN:-faun}" build "../$mode/$mode.fn" -o "$build/$mode"
done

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
for mode in "${modes[@]}"; do
  PATH=/nonexistent "$build/host" "$mode" "$build/" "$build/$mode"
done
