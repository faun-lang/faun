//! The compiler with its built-in targets.
use faun_tiny_aarch64::{Aarch64Linux, Aarch64Macos};
use faun_tiny_wasm32::Wasm32Wasi;
use faun_tiny_x86_64::X86_64Linux;
use std::process::ExitCode;

#[cfg(target_os = "linux")]
mod heap;

const LINUX: X86_64Linux = {
    use faun_tiny_x86_64::Helper;
    X86_64Linux(include!(concat!(env!("OUT_DIR"), "/x86_64-linux.rs")))
};
#[expect(clippy::unreadable_literal, reason = "generated instructions")]
const ARM: (Aarch64Macos, Aarch64Linux) = {
    use faun_tiny_aarch64::Helper;
    (
        Aarch64Macos(include!(concat!(env!("OUT_DIR"), "/aarch64-macos.rs"))),
        Aarch64Linux(include!(concat!(env!("OUT_DIR"), "/aarch64-linux.rs"))),
    )
};
const WASM: Wasm32Wasi = {
    use faun_tiny_wasm32::Helper;
    Wasm32Wasi(include!(concat!(env!("OUT_DIR"), "/wasm32-wasi.rs")))
};

/// The allocator of musl maps and unmaps memory dozens of times to build a
/// small program. This one asks for a few larger pieces and reuses them.
#[cfg(target_os = "linux")]
#[global_allocator]
static HEAP: heap::Heap = heap::Heap;

fn main() -> ExitCode {
    faun_tiny::cli::main(&[&LINUX, &ARM.0, &ARM.1, &WASM])
}
