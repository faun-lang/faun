#!/usr/bin/env bash
set -euo pipefail
die() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# -le 3 ]] || die "Usage: $0 [--window|--test|--capture] [FILE.glb] [REPLACEMENT.png]"
mode=${1:---test}
[[ $mode == --window || $mode == --test || $mode == --capture ]] || die "Expected --window, --test or --capture."
asset=${2:-}
reload=${3:-}
[[ -z $reload || ( $mode == --window && -n $asset ) ]] || die "A replacement PNG requires --window FILE.glb."
[[ -z $reload || $reload == /* ]] || reload="$PWD/$reload"
[[ $mode != --capture || -n $asset ]] || die "--capture needs a GLB fixture."
[[ -z $asset || $asset == /* ]] || asset="$PWD/$asset"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
repo=$(cd ../../.. && pwd)
build=$(mktemp -d)
resources=
trap 'if [[ -n $resources ]]; then rm -rf -- "$resources"; fi; rm -rf -- "$build"' EXIT
if [[ -z ${FAUN:-} ]]; then
  (cd "$repo" && cargo build --locked -p faun --target-dir "$repo/target")
  FAUN="$repo/target/debug/faun"
fi
faun=$(command -v "$FAUN")
rustc=$(command -v "${RUSTC:-rustc}")
target_flags=()
if [[ -z ${GLSLANG:-} ]]; then
  GLSLANG=$(command -v glslangValidator || command -v glslang) || die "Install glslang."
fi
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
    for shader in fill mix; do
      "$GLSLANG" -V "../rust-host/$shader.comp" -o "$build/$shader.spv"
    done
    link=(-C linker="$ld" -C linker-flavor=ld -L "$system" -L "$unwind" -C link-arg=-soname="$lib")
    ;;
  Darwin/arm64)
    backend=metal
    lib=libfaun_nogfx.dylib
    target_flags=(--small)
    xcode-select -p >/dev/null 2>&1 || die "Install Xcode Command Line Tools."
    local_sdl=${FAUN_NOGFX_SDL_DYLIB:-}
    if [[ -z $local_sdl ]]; then
      local_sdl="$(pkg-config --variable=libdir sdl3)/libSDL3.dylib"
    fi
    [[ $local_sdl == /* && -f $local_sdl ]] || die "SDL3/pkgconf required (brew install sdl3 pkgconf)."
    export FAUN_NOGFX_SDL_DYLIB="$local_sdl"
    link=(-C link-arg=-Wl,-install_name,@executable_path/libfaun_nogfx.dylib,-compatibility_version,1.0,-current_version,1.0)
    ;;
  *) die "This fixture supports x86-64 Linux or Apple Silicon macOS." ;;
esac
cfg=(--cfg faun_native_import --cfg faun_native_window)
args=()
if [[ $mode != --window ]]; then
  cfg+=(--cfg faun_window_test)
  args+=("$mode")
fi
if [[ $mode == --test ]]; then
  for stage in vert frag; do
    "$GLSLANG" -V "mesh.$stage" -o "$build/mesh.$stage.spv"
    if [[ $backend == metal ]]; then
      "${SPIRV_CROSS:-spirv-cross}" "$build/mesh.$stage.spv" --msl --output "$build/mesh.$stage.bin"
    else
      mv "$build/mesh.$stage.spv" "$build/mesh.$stage.bin"
    fi
  done
fi
if [[ -n $asset ]]; then
  cp "$asset" "$build/scene.glb"
fi
if [[ -n $asset || $mode == --test ]]; then
  for stage in vert frag; do
    "$GLSLANG" -V -I../gltf "../gltf/scene.$stage" -o "$build/scene.$stage.spv"
    if [[ $backend == metal ]]; then
      "${SPIRV_CROSS:-spirv-cross}" "$build/scene.$stage.spv" --msl --output "$build/scene.$stage.bin"
    else
      mv "$build/scene.$stage.spv" "$build/scene.$stage.bin"
    fi
    if [[ $mode == --test && -n $asset ]]; then
      "$GLSLANG" -V -I../gltf "geometry.$stage" -o "$build/geometry.$stage.spv"
      if [[ $backend == metal ]]; then
        "${SPIRV_CROSS:-spirv-cross}" "$build/geometry.$stage.spv" --msl --output "$build/geometry.$stage.bin"
      else
        mv "$build/geometry.$stage.spv" "$build/geometry.$stage.bin"
      fi
    fi
  done
fi
FAUN_NOGFX_SHADER_DIR="$build" "$rustc" --edition=2021 -O --crate-type cdylib --crate-name faun_nogfx   "${cfg[@]}" -D warnings -A dead_code "${link[@]}" ../rust-host/main.rs -o "$build/$lib"
if [[ $mode == --test || -z $asset ]]; then
  PATH=/nonexistent "$faun" build "${target_flags[@]}" viewer-window.fn -o "$build/viewer"
  (cd "$build" && PATH=/nonexistent ./viewer "${args[@]}")
fi
if [[ $mode == --test ]]; then
  PATH=/nonexistent "$faun" build "${target_flags[@]}" reload-test.fn -o "$build/reload"
  (cd "$build" && PATH=/nonexistent ./reload)
fi
if [[ -n $asset ]]; then
  if [[ $mode == --test ]]; then
    PATH=/nonexistent "$faun" build "${target_flags[@]}" viewer-geometry.fn -o "$build/geometry"
    (cd "$build" && PATH=/nonexistent ./geometry "${args[@]}" scene.glb)
  fi
  PATH=/nonexistent "$faun" build "${target_flags[@]}" viewer-textured.fn -o "$build/textured"
  if [[ -n $reload ]]; then
    # Faun file access is scoped to the working directory. Run in the
    # texture's directory so R observes an atomic rename as well as writes.
    # Keep shaders and GLB in a private subdirectory and never copy the PNG.
    reload_dir=$(cd -- "$(dirname -- "$reload")" && pwd -P)
    reload_name=$(basename -- "$reload")
    resources=$(mktemp -d "$reload_dir/.faun-viewer.XXXXXXXX")
    cp -- "$build/scene.glb" "$build/scene.vert.bin" "$build/scene.frag.bin" "$resources"
    prefix="${resources##*/}/"
    (cd "$reload_dir" && PATH=/nonexistent "$build/textured" --live "${prefix}scene.glb" "$prefix" "$reload_name")
  else
    (cd "$build" && PATH=/nonexistent ./textured "${args[@]}" scene.glb)
  fi
fi
