//! The compiler with its built-in targets.
use faun_tiny_aarch64::{Aarch64Linux, Aarch64Macos};
use faun_tiny_x86_64::X86_64Linux;
use std::process::ExitCode;

/// The allocator of musl maps and unmaps memory about a hundred times to build
/// a small program. This one asks for a few larger pieces and reuses them.
#[cfg(target_os = "linux")]
#[global_allocator]
static HEAP: dlmalloc::GlobalDlmalloc = dlmalloc::GlobalDlmalloc;

fn main() -> ExitCode {
    faun_tiny::cli::main(&[&X86_64Linux, &Aarch64Macos, &Aarch64Linux])
}
