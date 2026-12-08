#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  --window) if [[ $# == 1 ]]; then mode=window; output=; fi ;;
  --test|--combined|--direct) if [[ $# == 2 ]]; then mode=${1#--}; output=$2; fi ;;
esac
if [[ -z ${mode:-} ]]; then
  echo "Usage: $0 --window | (--test|--combined|--direct) OUTPUT.bmp" >&2
  exit 2
fi
[[ -z $output || $output == /* ]] || output="$PWD/$output"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for stage in vert frag comp; do
  if [[ $backend == metal && $stage == comp ]]; then
    cp terrain.comp.msl "$build/terrain.comp.msl"
    continue
  fi
  "${GLSLANG:-glslangValidator}" -V "terrain.$stage" -o "$build/terrain.$stage.spv"
  if [[ $backend == metal ]]; then
    "${SPIRV_CROSS:-spirv-cross}" "$build/terrain.$stage.spv" --msl --output "$build/terrain.$stage.msl"
  fi
done
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror terrain.c -o "$build/terrain" "${flags[@]}"
"${FAUN:-faun}" build terrain.fn -o "$build/controller"
"$build/terrain" "$backend" "$build" "$build/controller" "$mode" "$output"
