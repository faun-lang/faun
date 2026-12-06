//! The Arduino MKR `WiFi` 1010 target, through the real CLI and on the
//! emulated board its crate has.
mod support;

use std::path::{Path, PathBuf};
use std::process::Command;
use support::{Package, Ran, faun};

const TARGET: &str = "armv6m-mkr1010";

fn build(package: &Package, source: &Path) -> PathBuf {
    let output = package.entry().with_file_name("program");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "--target", TARGET, "-o"])
        .arg(&output)
        .arg(source)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    output.with_extension("bin")
}

fn run_for(milliseconds: u32, image: &Path) -> String {
    let board = Path::new(env!("CARGO_MANIFEST_DIR")).join("../targets/armv6m-mkr1010/board.py");
    let output = Command::new("python3")
        .arg(board)
        .args(["--for", &milliseconds.to_string()])
        .arg(image)
        .output()
        .expect("python3 on the path, as in the dev shell");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
fn blink_keeps_time() {
    let package = Package::new("mkr1010-blink", "main!(host) -> host.exit!(0)");
    let example =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../frontend/examples/mkr1010/blink.fn");
    assert_eq!(
        run_for(1150, &build(&package, &example)),
        "0 led on; 100 led off; 200 led on; 300 led off; 1000 led on; 1100 led off; running"
    );
}

/// The sleep keeps the compiler from evaluating the loop itself.
#[test]
fn exits_with_computed_status() {
    let package = Package::new(
        "mkr1010-status",
        "import std.host {Timer}

        collatz! : (Timer, U32, U32) -> U32
        collatz!(_, 1, steps) -> steps
        collatz!(timer, n, steps) -> (
          timer.sleep_ms!(1)
          collatz!(timer, if n % 2 == 0 then n / 2 else n * 3 + 1, steps + 1)
        )

        main!(host) -> (
          steps = collatz!(host.timer, 27, 0)
          host.exit!(U8.wrap(steps.to_nat()))
        )",
    );
    assert_eq!(
        run_for(1000, &build(&package, &package.entry())),
        "status 111"
    );
}

#[test]
fn explains_that_there_is_no_heap() {
    let package = Package::new(
        "mkr1010-heap",
        "count!(timer, n, kept) -> (
          timer.sleep_ms!(1)
          if n == 0 then kept.len() else count!(timer, n - 1, [n, *kept])
        )

        main!(host) -> (
          many = count!(host.timer, 1000, [])
          host.exit!(U8.wrap(many))
        )",
    );
    let Ran { status, stderr, .. } =
        faun(&["build", "--target", TARGET], &package.entry(), &[], b"");
    assert_ne!(status, Some(0));
    assert!(
        stderr.contains("armv6m-mkr1010 has no heap yet"),
        "{stderr}"
    );
}

#[test]
fn programs_cannot_reach_registers() {
    let package = Package::new(
        "mkr1010-bus",
        "import std.host {Bus}

        main!(host) -> host.exit!(0)",
    );
    let Ran { status, stderr, .. } =
        faun(&["check", "--target", TARGET], &package.entry(), &[], b"");
    assert_ne!(status, Some(0));
    assert!(stderr.contains("Bus"), "{stderr}");
}
