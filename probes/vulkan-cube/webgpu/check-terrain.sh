#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
browser=$(command -v "${CHROMIUM:-chromium}")
"${FAUN:-faun}" build --target wasm32-wasi ../terrain/terrain.fn -o "$build/terrain"
cp terrain.html terrain.js terrain-worker.js "$build/"
"${NODE:-node}" check-browser.mjs "$browser" "$build" /terrain.html
rm -rf "$build/profile"
"${NODE:-node}" check-browser.mjs "$browser" "$build" '/terrain.html?interactive=1&capture=1'
