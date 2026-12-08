#!/usr/bin/env bash
set -euo pipefail
example=${1:-cubes}
scene_args=()
entry=$example
case "$example" in
  triangle|cubes|grid) ;;
  grid-pair) entry=grid; scene_args=(pair);;
  *) echo "Use triangle, cubes, grid, or grid-pair" >&2; exit 2;;
esac
mode=${2:---offscreen}
output=${3:-"$example.bmp"}
[[ $output == /* ]] || output="$PWD/$output"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
case "$backend" in vulkan|metal) ;; *) echo "Use vulkan or metal" >&2; exit 2;; esac
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
"${GLSLANG:-glslangValidator}" -V cube.vert -o "$build/cube.vert.spv"
"${GLSLANG:-glslangValidator}" -V cube.frag -o "$build/cube.frag.spv"
shaders=(cube.vert cube.frag)
if [[ $entry == grid ]]; then
  shaders+=(grid.vert grid.comp)
  "${GLSLANG:-glslangValidator}" -V grid.vert -o "$build/grid.vert.spv"
  "${GLSLANG:-glslangValidator}" -V grid.comp -o "$build/grid.comp.spv"
fi
if [[ $backend == metal ]]; then
  for shader in "${shaders[@]}"; do
    "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
  done
fi
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror screen.c -o "$build/screen" "${flags[@]}"
if [[ -n ${WASI_RUNNER:-} ]]; then
  "${FAUN:-faun}" build --target wasm32-wasi "examples/$entry.fn" -o "$build/scene"
  "$WASI_RUNNER" "$build/scene.wasm" "${scene_args[@]}" > "$build/frames"
else
  "${FAUN:-faun}" build "examples/$entry.fn" -o "$build/scene"
  "$build/scene" "${scene_args[@]}" > "$build/frames"
fi
"$build/screen" "$mode" "$build" "$output" "$backend" < "$build/frames"
