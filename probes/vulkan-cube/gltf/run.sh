#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 || $# == 3 ]] || { echo "Usage: $0 FILE.glb --window|CAPTURE_PREFIX [direct|gpu]" >&2; exit 2; }
asset=$1
[[ $asset == /* ]] || asset="$PWD/$asset"
mode=$2
draw_mode=${3:-direct}
if [[ $mode == --window ]]; then mode=window; elif [[ $mode != /* ]]; then mode="$PWD/$mode"; fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
asset_flags=()
if [[ $(uname -s) == Darwin ]]; then
  backend=${NOGFX_BACKEND:-metal}
  # The normal AArch64 importer build hits the short test-bit branch range.
  asset_flags=(--small)
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for shader in scene.vert scene.frag; do
  "${GLSLANG:-glslangValidator}" -V "$shader" -o "$build/$shader.spv"
  if [[ $backend == metal ]]; then
    "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
  fi
done
if [[ $draw_mode == gpu ]]; then
  for stage in vert frag; do
    "${GLSLANG:-glslangValidator}" -V -DINDIRECT "scene.$stage" -o "$build/indirect.$stage.spv"
  done
  "${GLSLANG:-glslangValidator}" -V scene.comp -o "$build/scene.comp.spv"
  if [[ $backend == metal ]]; then
    for shader in indirect.vert indirect.frag scene.comp; do
      "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
    done
  fi
fi
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror gltf.c -o "$build/gltf" "${flags[@]}"
"${FAUN:-faun}" build "${asset_flags[@]}" asset.fn -o "$build/asset"
"${FAUN:-faun}" build orbit.fn -o "$build/orbit"
"$build/asset" < "$asset" > "$build/scene"
"$build/gltf" "$backend" "$build" "$build/orbit" "$build/scene" "$mode" "$draw_mode"
