#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
./run.sh both | tee "$build/rust.txt"
../terrain/run.sh --direct "$build/reference.bmp" | tee "$build/c.txt"
for mode in rust c; do
  grep -E '^(selection:|work:|image signatures:)' "$build/$mode.txt" >"$build/$mode.compare"
done
diff -u "$build/c.compare" "$build/rust.compare"
