#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
for file in gpu-plan.fn terrain/terrain.fn picking/picking.fn; do
  "${FAUN:-faun}" test "$file"
done
terrain/run.sh --test "$build/terrain.bmp"
picking/run.sh --test
rust-host/run.sh
