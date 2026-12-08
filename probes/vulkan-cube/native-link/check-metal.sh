#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
die() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# == 0 ]] || die "Usage: $0 (optional: FAUN=/path/to/faun)"
[[ $(uname -s)/$(uname -m) == Darwin/arm64 ]] || die "Run on Apple Silicon, outside Rosetta."
xcode-select -p >/dev/null 2>&1 || die "Install the Xcode Command Line Tools with: xcode-select --install"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
repo=$(cd ../../.. && pwd)
sdl=${FAUN_NOGFX_SDL_DYLIB:-}
if [[ -z $sdl ]]; then
  command -v pkg-config >/dev/null || die "pkg-config is missing. Run: brew install sdl3 pkgconf"
  sdl="$(pkg-config --variable=libdir sdl3)/libSDL3.dylib"
fi
[[ $sdl == /* && -f $sdl ]] || die "SDL3 is missing. Run: brew install sdl3 pkgconf"
if [[ -z ${FAUN:-} ]]; then
  (cd "$repo" && cargo build --locked -p faun --target-dir "$repo/target")
  FAUN="$repo/target/debug/faun"
fi
faun=$(command -v "$FAUN")
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

# Keep loader/ABI failures distinct from GPU failures.
FAUN="$faun" ./check-darwin-abi.sh

# The same Faun source used on Linux now drives real Metal, via a Rust dylib.
FAUN_NOGFX_SDL_DYLIB="$sdl" "${RUSTC:-rustc}" --edition=2021 -O \
  --crate-type cdylib --crate-name faun_nogfx --cfg faun_native_import -A dead_code \
  -C link-arg=-Wl,-install_name,@executable_path/libfaun_nogfx.dylib,-compatibility_version,1.0,-current_version,1.0 \
  ../rust-host/main.rs -o "$build/libfaun_nogfx.dylib"
PATH=/nonexistent "$faun" build --target aarch64-macos mix.fn -o "$build/picker"
otool -L "$build/picker" | grep -F '@executable_path/libfaun_nogfx.dylib'
codesign --verify --strict "$build/picker"
actual=$(cd / && PATH=/nonexistent "$build/picker" swap)
[[ $actual == '17 13' ]] || die "Unexpected Metal output: $actual"
[[ $(cd / && PATH=/nonexistent "$build/picker") == '17 17' ]] || die "Unexpected Metal output without swapping."
printf 'Native Faun received Metal results: %s\n' "$actual"

mv "$build/libfaun_nogfx.dylib" "$build/hidden.dylib"
if "$build/picker" >"$build/no-library.log" 2>&1; then
  die "Imported program unexpectedly ran without its runtime."
fi
grep -F libfaun_nogfx.dylib "$build/no-library.log"
