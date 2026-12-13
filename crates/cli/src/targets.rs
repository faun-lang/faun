//! Targets built into this binary and the default for this host.

use faun_aarch64_macos::Aarch64Macos;
use faun_armv6m_mkr1010::Armv6mMkr1010;
use faun_machine::targets::Target;
use faun_mos6502::{Mos6502Nes, Mos6502Sim65};
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64Linux;
use faun_x86_64_windows::X86_64Windows;

const TARGETS: [&dyn Target; 7] = [
    &X86_64Linux,
    &X86_64Windows,
    &Wasm32Wasi,
    &Mos6502Sim65,
    &Mos6502Nes,
    &Aarch64Macos,
    &Armv6mMkr1010,
];

pub(crate) const NATIVE: Option<&dyn Target> =
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        Some(&X86_64Linux)
    } else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        Some(&Aarch64Macos)
    } else if cfg!(all(target_arch = "x86_64", target_os = "windows")) {
        Some(&X86_64Windows)
    } else {
        None
    };

pub(crate) fn named(name: &str) -> Result<&'static dyn Target, String> {
    TARGETS
        .into_iter()
        .find(|target| target.name() == name)
        .ok_or_else(expected_targets)
}

fn expected_targets() -> String {
    let names = TARGETS.map(Target::name);
    let (last, others) = names.split_last().expect("the compiler has a target");
    format!("expected {} or {last}", others.join(", "))
}
