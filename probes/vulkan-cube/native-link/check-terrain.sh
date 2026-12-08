#!/usr/bin/env bash
set -euo pipefail
die() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# == 0 ]] || die "Usage: $0 (optional: FAUN=/path/to/faun)"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
repo=$(cd ../../.. && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
if [[ -z ${FAUN:-} ]]; then
  (cd "$repo" && cargo build --locked -p faun --target-dir "$repo/target")
  FAUN="$repo/target/debug/faun"
fi
faun=$(command -v "$FAUN")
rustc=$(command -v "${RUSTC:-rustc}")
if [[ -z ${GLSLANG:-} ]]; then
  GLSLANG=$(command -v glslangValidator || command -v glslang) || die "Install glslang."
fi
export GLSLANG
case "$(uname -s)/$(uname -m)" in
  Linux/x86_64)
    backend=vulkan
    lib=libfaun_nogfx.so
    ld=$(command -v "${LD:-ld}")
    system=${SYSTEM_LIBDIR:-/usr/lib/x86_64-linux-gnu}
    unwind=${UNWIND_LIBDIR:-}
    if [[ -z $unwind ]]; then
      for candidate in /usr/lib/gcc/x86_64-linux-gnu/*/libgcc_s.so; do
        if [[ -f $candidate ]]; then unwind=${candidate%/*}; break; fi
      done
    fi
    [[ -f $unwind/libgcc_s.so ]] || die "Set UNWIND_LIBDIR to the directory containing libgcc_s.so."
    for shader in ../terrain/terrain.{vert,frag,comp} ../rust-host/{mix,fill}.comp; do
      "$GLSLANG" -V "$shader" -o "$build/${shader##*/}.spv"
    done
    # The tiny original native probe expects these filenames.
    mv "$build/fill.comp.spv" "$build/fill.spv"
    mv "$build/mix.comp.spv" "$build/mix.spv"
    link=(-C linker="$ld" -C linker-flavor=ld -L "$system" -L "$unwind" -C link-arg=-soname="$lib")
    ;;
  Darwin/arm64)
    backend=metal
    lib=libfaun_nogfx.dylib
    xcode-select -p >/dev/null 2>&1 || die "Install Xcode Command Line Tools."
    local_sdl=${FAUN_NOGFX_SDL_DYLIB:-}
    if [[ -z $local_sdl ]]; then
      local_sdl="$(pkg-config --variable=libdir sdl3)/libSDL3.dylib"
    fi
    [[ $local_sdl == /* && -f $local_sdl ]] || die "SDL3/pkgconf required (brew install sdl3 pkgconf)."
    export FAUN_NOGFX_SDL_DYLIB="$local_sdl"
    for stage in vert frag; do
      "$GLSLANG" -V "../terrain/terrain.$stage" -o "$build/terrain.$stage.spv"
      "${SPIRV_CROSS:-spirv-cross}" "$build/terrain.$stage.spv" --msl --output "$build/terrain.$stage.msl"
    done
    link=(-C link-arg=-Wl,-install_name,@executable_path/libfaun_nogfx.dylib,-compatibility_version,1.0,-current_version,1.0)
    ;;
  *) die "This fixture supports x86-64 Linux or Apple Silicon macOS." ;;
esac

FAUN_NOGFX_SHADER_DIR="$build" "$rustc" --edition=2021 -O --crate-type cdylib --crate-name faun_nogfx \
  --cfg faun_native_import --cfg faun_native_terrain -D warnings -A dead_code "${link[@]}" \
  ../rust-host/main.rs -o "$build/$lib"
PATH=/nonexistent "$faun" build terrain.fn -o "$build/native-terrain"
if [[ $backend == metal ]]; then
  codesign --verify --strict "$build/native-terrain"
  otool -L "$build/native-terrain" | grep -F "@executable_path/$lib"
else
  readelf -d "$build/native-terrain" | grep -F "Shared library: [$lib]"
fi
(cd / && FAUN_NOGFX_TERRAIN_SHADERS="$build" PATH=/nonexistent "$build/native-terrain") | tee "$build/native.txt"
FAUN="$faun" NOGFX_BACKEND="$backend" ../terrain/run.sh --direct "$build/reference.bmp" | tee "$build/reference.txt"
for mode in native reference; do
  grep -E '^(selection:|work:|image signatures:|3,072 tile-center)' "$build/$mode.txt" >"$build/$mode.compare"
done
diff -u "$build/reference.compare" "$build/native.compare"
echo "Native terrain matched the direct reference."
