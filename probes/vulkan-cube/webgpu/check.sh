#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
browser=$(command -v "${CHROMIUM:-chromium}")
"${FAUN:-faun}" test probe.fn
"${FAUN:-faun}" build --target wasm32-wasi probe.fn -o "$build/probe"
"${FAUN:-faun}" build --target x86_64-linux probe.fn -o "$build/native"
"$build/native" >"$build/native.plan"
cp index.html probe.js "$build/"
"${NODE:-node}" check-browser.mjs "$browser" "$build"
