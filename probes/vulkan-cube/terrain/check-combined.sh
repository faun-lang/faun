#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for mode in combined direct; do
  ./run.sh "--$mode" "$build/$mode.bmp" | tee "$build/$mode.txt"
  grep -E '^(selection:|work:|image signatures:)' "$build/$mode.txt" >"$build/$mode.compare"
done
diff -u "$build/direct.compare" "$build/combined.compare"
cmp "$build/direct.bmp" "$build/combined.bmp"
