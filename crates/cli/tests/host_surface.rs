//! What each host answers for, held alike across the hosts that share it.
//!
//! A program reaching only what several hosts share builds for each of them,
//! so what they share must have one type everywhere. Each file under
//! `host-surface/` spells out a tier of it, every method's type written
//! out: the streams every host has, what a host with an operating system
//! adds, and sockets. Each target in a tier checks its file, and each
//! target outside it refuses it, so a method that drifts on one host, or a
//! host gaining or losing a tier, fails here rather than in a program that
//! ran elsewhere. What only one host has, such as its own plumbing, is that
//! host's alone and is not held here.
mod support;

use std::path::Path;
use support::{Ran, faun};

const TARGETS: [&str; 5] = [
    "x86_64-linux",
    "aarch64-macos",
    "wasm32-wasi",
    "mos6502-sim65",
    // A console has none of what the others share: a picture and
    // controllers are its own.
    "mos6502-nes",
];

/// Each tier, and the targets that answer for it.
const TIERS: [(&str, &[&str]); 3] = [
    (
        "streams",
        &[
            "x86_64-linux",
            "aarch64-macos",
            "wasm32-wasi",
            "mos6502-sim65",
        ],
    ),
    ("hosted", &["x86_64-linux", "aarch64-macos", "wasm32-wasi"]),
    ("network", &["x86_64-linux", "aarch64-macos"]),
];

#[test]
fn every_host_in_a_tier_answers_for_it_alike() {
    for (tier, supporting) in TIERS {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/host-surface")
            .join(format!("{tier}.fn"));
        for target in TARGETS {
            let Ran {
                status,
                stderr: said,
                ..
            } = faun(&["check", "--target", target], &path, &[], b"");
            if supporting.contains(&target) {
                assert_eq!(status, Some(0), "{target} should answer for {tier}: {said}");
            } else {
                assert_ne!(status, Some(0), "{target} answers for {tier}, not listed");
            }
        }
    }
}

/// What every host module shares is checked by its own expectations, which
/// the standard package's tests do not reach: the shared poller's
/// bookkeeping among them, which no host's kernel is needed to run.
#[test]
fn the_shared_host_module_holds_its_expectations() {
    let standard = Path::new(env!("CARGO_MANIFEST_DIR")).join("../frontend/standard");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["test"])
        .arg(standard.join("hosts/common.fn"))
        .env("FAUN_STD", &standard)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
