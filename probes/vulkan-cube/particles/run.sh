#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]] || { echo "Usage: $0 --window|--test SNAPSHOT.bmp" >&2; exit 2; }
case "$1" in --window) mode=window;; --test) mode=test;; *) exit 2;; esac
output=$2
[[ $output == /* ]] || output="$PWD/$output"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for stage in comp vert frag; do
  "${GLSLANG:-glslangValidator}" -V "particles.$stage" -o "$build/particles.$stage.spv"
  if [[ $backend == metal ]]; then
    "${SPIRV_CROSS:-spirv-cross}" "$build/particles.$stage.spv" --msl --output "$build/particles.$stage.msl"
  fi
done
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror particles.c -o "$build/particles" "${flags[@]}"
"${FAUN:-faun}" build particles.fn -o "$build/controller"
"$build/particles" "$backend" "$build" "$build/controller" "$mode" "$output"
