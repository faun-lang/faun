//! Pure functions on other processors, as programs run on this machine.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support;
use crate::support::Package;

use std::path::Path;
use std::process::Command;

fn expected(watched: &str) -> String {
    format!(
        "run: equal\n\
         map: equal\n\
         map of few: [[], [8], [2, 3, 4], [1, 2, 3, 4, 5, 6, 7, 8, 9]]\n\
         numbers: equal\n\
         many at once: 171700\n\
         many in turn: 5000\n\
         watched: {watched} True 9070638138033298624\n"
    )
}

/// The results are the same where the program may open no more than a
/// watcher, and so has no thread but its first.
#[test]
fn cores_compute_what_program_would() {
    let scenes = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/workers/cores.fn");
    let package = Package::empty("cores");
    let built = package.root().join("cores");
    let output = format!("--output={}", built.display());
    let ran = support::faun(&["build", &output], &scenes, &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    for (limit, watched) in [("1024", "[4]"), ("4", "[]")] {
        let ran = Command::new("sh")
            .args(["-c", "ulimit -n \"$1\"; exec \"$0\""])
            .arg(&built)
            .arg(limit)
            .output()
            .unwrap();
        let said = String::from_utf8(ran.stdout).unwrap();
        assert_eq!(said, expected(watched), "with {limit} descriptors");
        assert!(ran.status.success(), "with {limit} descriptors");
    }
}
