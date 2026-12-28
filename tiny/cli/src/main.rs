//! The compiler with its built-in targets.
use faun_tiny_aarch64::{Aarch64Linux, Aarch64Macos};
use faun_tiny_x86_64::X86_64Linux;
use std::process::ExitCode;

fn main() -> ExitCode {
    faun_tiny::cli::main(&[&X86_64Linux, &Aarch64Macos, &Aarch64Linux])
}
