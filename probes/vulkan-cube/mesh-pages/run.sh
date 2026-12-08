#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for shader in mesh.vert mesh.frag; do
  "${GLSLANG:-glslangValidator}" -V "$shader" -o "$build/$shader.spv"
  if [[ $backend == metal ]]; then
    "${SPIRV_CROSS:-spirv-cross}" "$build/$shader.spv" --msl --output "$build/$shader.msl"
  fi
done
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror mesh.c -o "$build/mesh" "${flags[@]}"
"${FAUN:-faun}" build meshes.fn -o "$build/controller"
"$build/mesh" "$backend" "$build" "$build/controller"
