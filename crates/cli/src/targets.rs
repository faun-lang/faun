//! Targets built into this binary and the default for this host.

use faun_aarch64_macos::Aarch64Macos;
use faun_armv6m_mkr1010::Armv6mMkr1010;
use faun_machine::targets::Target;
use faun_mos6502::{Mos6502Nes, Mos6502Sim65};
use faun_wasm32_wasi::Wasm32Wasi;
use faun_x86_64_linux::X86_64_LINUX;
use faun_x86_64_windows::X86_64_WINDOWS;

const TARGETS: [&dyn Target; 7] = [
    &X86_64_LINUX,
    &X86_64_WINDOWS,
    &Wasm32Wasi,
    &Mos6502Sim65,
    &Mos6502Nes,
    &Aarch64Macos,
    &Armv6mMkr1010,
];

pub(crate) const NATIVE: Option<&dyn Target> =
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        Some(&X86_64_LINUX)
    } else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        Some(&Aarch64Macos)
    } else if cfg!(all(target_arch = "x86_64", target_os = "windows")) {
        Some(&X86_64_WINDOWS)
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

/// `target` at the instruction set level named `level`, or at this
/// machine's highest for `native`.
pub(crate) fn at_level(
    target: &'static dyn Target,
    level: &str,
) -> Result<&'static dyn Target, String> {
    let levels = target.levels();
    if levels.is_empty() {
        let leveled: Vec<_> = TARGETS
            .into_iter()
            .filter(|target| !target.levels().is_empty())
            .map(Target::name)
            .collect();
        return Err(format!(
            "{} has no levels; `--level` applies to {}",
            target.name(),
            leveled.join(" and ")
        ));
    }
    if level == "native" {
        return native(levels)
            .ok_or_else(|| "`native` is this machine's level, and it is not x86-64".to_owned());
    }
    levels
        .iter()
        .copied()
        .find(|leveled| leveled.level() == Some(level))
        .ok_or_else(|| {
            let names: Vec<_> = levels
                .iter()
                .filter_map(|leveled| leveled.level())
                .collect();
            format!("expected {} or native", names.join(", "))
        })
}

/// The highest of `levels` this machine has, by the x86-64 psABI's list of
/// each level's features, or nothing where it is not x86-64.
#[cfg(target_arch = "x86_64")]
fn native(levels: &'static [&'static dyn Target]) -> Option<&'static dyn Target> {
    use std::arch::is_x86_feature_detected as has;
    let v2 = has!("cmpxchg16b")
        && has!("popcnt")
        && has!("sse3")
        && has!("ssse3")
        && has!("sse4.1")
        && has!("sse4.2");
    let v3 = v2
        && has!("avx")
        && has!("avx2")
        && has!("bmi1")
        && has!("bmi2")
        && has!("f16c")
        && has!("fma")
        && has!("lzcnt")
        && has!("movbe")
        && has!("xsave");
    let v4 = v3
        && has!("avx512f")
        && has!("avx512bw")
        && has!("avx512cd")
        && has!("avx512dq")
        && has!("avx512vl");
    levels
        .get(usize::from(v2) + usize::from(v3) + usize::from(v4))
        .copied()
}

#[cfg(not(target_arch = "x86_64"))]
const fn native(_: &'static [&'static dyn Target]) -> Option<&'static dyn Target> {
    None
}
