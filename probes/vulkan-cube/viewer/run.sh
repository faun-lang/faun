#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 --test | IMAGE.bmp" >&2; exit 2; }
input=$1
if [[ $input != --test && $input != /* ]]; then input="$PWD/$input"; fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
backend=${NOGFX_BACKEND:-vulkan}
if [[ $(uname -s) == Darwin ]]; then backend=${NOGFX_BACKEND:-metal}; fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
sdl_flags=${SDL_FLAGS:-$(pkg-config --cflags --libs sdl3)}
read -r -a flags <<< "$sdl_flags"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror viewer.c -o "$build/viewer" "${flags[@]}"
"${FAUN:-faun}" build viewer.fn -o "$build/controller"
if [[ $input == --test ]]; then
  "$build/controller" test | "$build/viewer" --test "$backend"
else
  "$build/viewer" "$input" "$build/controller" "$backend"
fi
