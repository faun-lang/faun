#!/usr/bin/env bash
set -euo pipefail
die() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# -le 3 ]] || die "Usage: $0 [--window|--test|--capture|--instances|--grid|--shadow|--test-shadow] [FILE.glb] [REPLACEMENT.png]"
mode=${1:---test}
case "$mode" in
  --window|--test|--capture|--instances|--capture-instances|--grid|--shadow|--test-shadow) ;;
  *) die "Unknown viewer mode: $mode";;
esac
asset=${2:-}
reload=${3:-}
[[ -z $reload || ( $mode == --window && -n $asset ) ]] || die "A replacement PNG requires --window FILE.glb."
[[ -z $reload || $reload == /* ]] || reload="$PWD/$reload"
[[ ( $mode != --capture && $mode != --grid ) || -n $asset ]] || die "$mode needs a GLB fixture."
[[ ( $mode != --instances && $mode != --capture-instances && $mode != --test-shadow ) || -z $asset ]] || die "$mode does not take an asset."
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
if [[ $mode != --window && $mode != --shadow ]]; then
  cfg+=(--cfg faun_window_test)
  args+=("$mode")
fi
case "$mode" in
  --shadow|--test-shadow)
    compile_shadow() {
      local src=$1 dest=$2
      shift 2
      "$GLSLANG" -V -I../gltf "$@" "$src" -o "$build/$dest.spv"
      if [[ $backend == metal ]]; then
        # Keep base color at slot 0 and sampled depth at slot 1 on Metal too.
        "${SPIRV_CROSS:-spirv-cross}" "$build/$dest.spv" --msl --msl-decoration-binding --output "$build/$dest.bin"
      else
        mv "$build/$dest.spv" "$build/$dest.bin"
      fi
    }
    compile_shadow ../gltf/scene.vert shadow-depth.vert -DSHADOW_DEPTH
    compile_shadow shadow-depth.frag shadow-depth.frag
    compile_shadow ../gltf/scene.vert shadow-color.vert -DSHADOWED
    compile_shadow ../gltf/scene.frag shadow-color.frag -DSHADOWED
    FAUN_NOGFX_SHADER_DIR="$build" "$rustc" --edition=2021 -O --crate-type cdylib --crate-name faun_nogfx \
      "${cfg[@]}" -D warnings -A dead_code "${link[@]}" ../rust-host/main.rs -o "$build/$lib"
    PATH=/nonexistent "$faun" build "${target_flags[@]}" viewer-textured.fn -o "$build/viewer"
    shadow_args=("$mode")
    if [[ -n $asset ]]; then
      cp "$asset" "$build/scene.glb"
      shadow_args+=(scene.glb)
    fi
    (cd "$build" && PATH=/nonexistent ./viewer "${shadow_args[@]}")
    exit
    ;;
esac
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
case "$mode" in
  --test|--instances|--capture-instances|--grid)
    for stage in vert frag; do
      "$GLSLANG" -V -DINSTANCED -I../gltf "../gltf/scene.$stage" -o "$build/instance.$stage.spv"
      if [[ $backend == metal ]]; then
        "${SPIRV_CROSS:-spirv-cross}" "$build/instance.$stage.spv" --msl --output "$build/instance.$stage.bin"
      else
        mv "$build/instance.$stage.spv" "$build/instance.$stage.bin"
      fi
    done
    ;;
esac
FAUN_NOGFX_SHADER_DIR="$build" "$rustc" --edition=2021 -O --crate-type cdylib --crate-name faun_nogfx   "${cfg[@]}" -D warnings -A dead_code "${link[@]}" ../rust-host/main.rs -o "$build/$lib"
if [[ $mode == --test || $mode == --instances || $mode == --capture-instances ]]; then
  PATH=/nonexistent "$faun" build "${target_flags[@]}" instance-viewer.fn -o "$build/instances"
  (cd "$build" && PATH=/nonexistent ./instances "$mode")
  if [[ $mode != --test ]]; then exit 0; fi
fi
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
  if [[ $mode == --grid ]]; then
    (cd "$build" && PATH=/nonexistent ./textured --grid scene.glb)
  elif [[ -n $reload ]]; then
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
    if [[ $mode == --test ]]; then
      (cd "$build" && PATH=/nonexistent ./textured --test-grid scene.glb)
    fi
  fi
fi
