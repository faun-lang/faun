//! Runs the sha256 benchmark the ratchet measures, built for this machine,
//! on inputs too long for the library's expectations.
//!
//! The benchmark reads its input whole and prints the digest through the
//! faun-lang/sha256 library. The digest of a million a's is the one FIPS
//! 180-4 gives. The digest of every other input is the one the `sha2` crate
//! gives. The library's own check workflow also hashes these lengths a piece
//! at a time.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fmt::Write;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::support::{self, pipe};
use sha2::{Digest, Sha256};

/// Uses a fixed xorshift so the input is the same every run.
fn generate_noise(len: usize) -> Vec<u8> {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()[3]
        })
        .collect()
}

/// The benchmark built into a folder of its own, removed when dropped.
struct Built(PathBuf);

impl Built {
    fn new() -> Self {
        // Numbered because `cargo test` runs a file's tests in parallel in
        // one process, and each builds into, and then removes, its own.
        static CREATED: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "faun-sha256-{}-{}",
            std::process::id(),
            CREATED.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&directory).unwrap();
        let status = Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("build")
            .arg(format!("--output={}", directory.join("sha256").display()))
            .arg(support::ratchet_program("sha256").join("main.fn"))
            .status()
            .unwrap();
        assert!(status.success(), "the sha256 benchmark builds");
        Self(directory)
    }

    fn digest(&self, input: &[u8]) -> String {
        let output = pipe(&mut Command::new(self.0.join("sha256")), input);
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    }
}

impl Drop for Built {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .fold(String::new(), |mut hex, byte| {
            write!(hex, "{byte:02x}").unwrap();
            hex
        })
}

#[test]
fn million_a_matches_fips() {
    assert_eq!(
        Built::new().digest(&vec![b'a'; 1_000_000]),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0\n"
    );
}

/// The lengths fall either side of a block and of the padding's edge.
#[test]
fn lengths_match_sha2_crate() {
    let built = Built::new();
    let lengths = [
        0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 1000, 65_535, 65_536, 65_537, 65_600, 3_000_017,
    ];
    for len in lengths {
        let input = generate_noise(len);
        assert_eq!(
            built.digest(&input),
            format!("{}\n", hex(&input)),
            "{len} bytes"
        );
    }
}
