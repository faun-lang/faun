#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ( $1 != --test && $1 != --window ) ]]; then
  echo "Usage: $0 --test | --window" >&2
  exit 2
fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for shader in build.comp query.comp picking.vert picking.frag; do
  "${GLSLANG:-glslangValidator}" -V "$shader" -o "$build/$shader.spv"
  if [[ $backend == metal ]]; then
    "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
  fi
done
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror picking.c -o "$build/picking" "${flags[@]}"
"${FAUN:-faun}" build picking.fn -o "$build/controller"
"$build/picking" "$backend" "$build" "$build/controller" "${1#--}"
