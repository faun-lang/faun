#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
[[ $(uname -s)/$(uname -m) == Darwin/arm64 ]] || { echo "Run on Apple Silicon, outside Rosetta." >&2; exit 1; }
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
faun=$(command -v "${FAUN:-faun}")
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

# Isolate dyld and the calling convention from SDL and Metal.
PATH=/nonexistent "$faun" build --target aarch64-macos abi-macos.fn -o "$build/abi"
xcrun clang -arch arm64 -dynamiclib abi-macos.s -Wl,-install_name,@executable_path/libfaun_nogfx.dylib,-compatibility_version,1.0,-current_version,1.0 \
  -o "$build/libfaun_nogfx.dylib"
codesign --verify --strict "$build/abi"
[[ $(cd / && PATH=/nonexistent "$build/abi" check) == '246' ]] || { echo "Wrong Darwin ABI result" >&2; exit 1; }
[[ $(cd / && PATH=/nonexistent "$build/abi" check again) == '250' ]] || { echo "Wrong Darwin ABI result with live values across the call" >&2; exit 1; }
echo "Native Darwin calls passed with volatile registers clobbered."

mv "$build/libfaun_nogfx.dylib" "$build/hidden.dylib"
if "$build/abi" check >"$build/no-library.log" 2>&1; then
  echo "Imported program unexpectedly ran without its runtime." >&2
  exit 1
fi
grep -F libfaun_nogfx.dylib "$build/no-library.log"

cat > "$build/plain.fn" <<'FAUN'
package {}
main!(host) -> host.exit!(0)
FAUN
PATH=/nonexistent "$faun" build --target aarch64-macos "$build/plain.fn" -o "$build/plain"
if otool -L "$build/plain" | grep -qF libfaun_nogfx.dylib; then
  echo "A regular Faun binary should not load the graphics adapter." >&2
  exit 1
fi
PATH=/nonexistent "$build/plain"
