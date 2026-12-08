#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]] || { echo "Usage: $0 array|mixed --window|CAPTURE_PREFIX" >&2; exit 2; }
layout=$1
mode=$2
if [[ $mode == --window ]]; then mode=window; elif [[ $mode != /* ]]; then mode="$PWD/$mode"; fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
"${GLSLANG:-glslangValidator}" -V tile.vert -o "$build/tile.vert.spv"
"${GLSLANG:-glslangValidator}" -V tile.frag -o "$build/tile.frag.spv"
"${GLSLANG:-glslangValidator}" -V -DMIXED tile.frag -o "$build/mixed.frag.spv"
if [[ $backend == metal ]]; then
  for shader in tile.vert tile.frag mixed.frag; do
    "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
  done
fi
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror tilemap.c -o "$build/tilemap" "${flags[@]}"
"${FAUN:-faun}" build map.fn -o "$build/controller"
"$build/tilemap" "$layout" "$backend" "$build" "$build/controller" "$mode"
