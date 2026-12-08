#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
"${FAUN:-faun}" test map.fn
"${FAUN:-faun}" build map.fn -o "$build/controller"
"$build/controller" </dev/null > "$build/scene"
./run.sh array "$build/array"
./run.sh mixed "$build/mixed"
python3 -B check.py "$build/array" "$build/mixed" "$build/scene"
