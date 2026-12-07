//! Checks that every host in a tier gives the tier's methods the same types.
//!
//! A program that uses only what several hosts share builds for each of
//! them, so each shared method needs one type everywhere. Each file under
//! `host-surface/` writes out a tier with every method's type: the streams
//! every host has, what a host with an operating system adds, and sockets.
//! Each target in a tier checks its file and each target outside it rejects
//! it, so a method that drifts on one host, or a host that gains or loses a
//! tier, fails here rather than in a program that ran elsewhere. What only
//! one host has, such as its own plumbing, is not checked here.
mod support;

use std::path::Path;
use support::{Ran, faun};

const TARGETS: [&str; 7] = [
    "x86_64-linux",
    "x86_64-windows",
    "aarch64-macos",
    "wasm32-wasi",
    "mos6502-sim65",
    // A console has none of what the others share: a picture and
    // controllers are its own.
    "mos6502-nes",
    // A board has a light and a timer.
    "armv6m-mkr1010",
];

const TIERS: [(&str, &[&str]); 3] = [
    (
        "streams",
        &[
            "x86_64-linux",
            "x86_64-windows",
            "aarch64-macos",
            "wasm32-wasi",
            "mos6502-sim65",
        ],
    ),
    (
        "hosted",
        &[
            "x86_64-linux",
            "x86_64-windows",
            "aarch64-macos",
            "wasm32-wasi",
        ],
    ),
    ("network", &["x86_64-linux", "aarch64-macos"]),
];

#[test]
fn hosts_in_tier_agree() {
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

/// The standard package's tests do not reach the expectations of what hosts
/// share, such as the poller's bookkeeping, or of how each system lays out what
/// it reads and writes.
#[test]
fn host_module_expectations_hold() {
    let standard = Path::new(env!("CARGO_MANIFEST_DIR")).join("../frontend/std");
    for module in [
        "hosts/common.fn",
        "hosts/polling.fn",
        "hosts/windows.fn",
        "systems/x86_64-linux.fn",
    ] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["test"])
            .arg(standard.join(module))
            .env("FAUN_STD", &standard)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{module}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
