#!/usr/bin/env bash
set -euo pipefail

die() { printf '%s\n' "$*" >&2; exit 1; }

install=false
case "${1:-}" in
  "") ;;
  --install) install=true ;;
  -h|--help)
    echo "Usage: $0 [--install]"
    echo "Build and run the Metal comparison. --install opts into Homebrew test dependencies."
    exit 0
    ;;
  *) die "Usage: $0 [--install]" ;;
esac
[[ $# -le 1 ]] || die "Usage: $0 [--install]"

[[ $(uname -s) == Darwin ]] || die "This test needs macOS."
[[ $(uname -m) == arm64 ]] || die "This test needs an Apple Silicon shell. If Terminal is using Rosetta, reopen it natively."
xcode-select -p >/dev/null 2>&1 || die "Install the Xcode Command Line Tools with: xcode-select --install"
if [[ -z ${FAUN:-} ]]; then
  command -v cargo >/dev/null || die "Install Rust with rustup, then rerun this script."
fi

if "$install"; then
  command -v brew >/dev/null || die "Homebrew is not on PATH."
  brew install sdl3 glslang spirv-cross pkgconf
fi

packages="brew install sdl3 glslang spirv-cross pkgconf"
command -v pkg-config >/dev/null && pkg-config --exists sdl3 ||
  die "SDL3 or pkg-config is missing. Run: $packages"
command -v "${SPIRV_CROSS:-spirv-cross}" >/dev/null ||
  die "SPIRV-Cross is missing. Run: $packages"
if [[ -z ${GLSLANG:-} ]]; then
  GLSLANG=$(command -v glslangValidator || command -v glslang) ||
    die "glslang is missing. Run: $packages"
fi

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../.." && pwd)
if [[ -z ${FAUN:-} ]]; then
  (cd "$repo" && cargo build --locked -p faun --target-dir "$repo/target")
  FAUN="$repo/target/debug/faun"
fi

NOGFX_BACKEND=metal FAUN="$FAUN" GLSLANG="$GLSLANG" "$here/check-combined.sh"
