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

/// Each program sleeps in its loop, which keeps the compiler from evaluating
/// it, and exits with a checksum of what it built.
const HEAP_PROGRAMS: [(&str, u8, &str); 6] = [
    (
        "lists",
        100,
        "build!(timer, n, kept) -> (
          timer.sleep_ms!(1)
          if n == 0 then kept else build!(timer, n - 1, [n * n, *kept])
        )

        main!(host) -> (
          squares = build!(host.timer, 100, [])
          kept = squares.map(|n| n + 1).filter(|n| n % 3 == 0)
          host.exit!(U8.wrap(kept.sum() + squares.reverse().len()))
        )",
    ),
    // Bytes are copied from and to addresses no word is loaded from.
    (
        "unaligned bytes",
        52,
        "start : List(U8)
        start = List.range(40).map(|n| U8.wrap(n * 7))

        shift!(timer, n, bytes) -> (
          timer.sleep_ms!(1)
          if n == 0 then bytes else shift!(timer, n - 1, bytes.drop(1).concat(bytes.take(9)).take(40))
        )

        main!(host) -> (
          out = shift!(host.timer, 33, start)
          total = out.fold(0, |acc, b| (acc * 31 + b.to_nat()) % 251)
          host.exit!(U8.wrap(total))
        )",
    ),
    (
        "text",
        216,
        "say!(timer, n, text) -> (
          timer.sleep_ms!(1)
          if n == 0 then text else say!(timer, n - 1, \"${text}${n},\")
        )

        main!(host) -> (
          text = say!(host.timer, 30, \"x\")
          host.exit!(U8.wrap(text.to_utf8().map(|b| b.to_nat()).sum()))
        )",
    ),
    // The digits of 60 factorial, a number of 272 bits.
    (
        "factorial",
        32,
        "fact!(timer, n, acc) -> (
          timer.sleep_ms!(1)
          if n == 0 then acc else fact!(timer, n - 1, acc * n)
        )

        main!(host) -> (
          big = fact!(host.timer, 60, 1)
          host.exit!(U8.wrap(big.to_str().to_utf8().map(|b| b.to_nat() - 48).sum()))
        )",
    ),
    // Far more is allocated in all than the board has.
    (
        "churn",
        135,
        "turn!(timer, n, kept) -> (
          timer.sleep_ms!(1)
          next = List.range(n % 37).map(|k| k * n)
          if n == 0 then kept else turn!(timer, n - 1, [next, *kept].take(20))
        )

        main!(host) -> (
          kept = turn!(host.timer, 3000, [])
          host.exit!(U8.wrap(kept.map(|row| row.sum()).sum()))
        )",
    ),
    // A full heap ends a program with status two.
    (
        "a full heap",
        2,
        "more!(timer, n, kept) -> (
          timer.sleep_ms!(1)
          if n == 0 then kept else more!(timer, n - 1, [n, *kept])
        )

        main!(host) -> (
          kept = more!(host.timer, 100000, [])
          host.exit!(U8.wrap(kept.sum()))
        )",
    ),
];

#[test]
fn allocates_in_the_memory_the_board_has() {
    for (name, status, source) in HEAP_PROGRAMS {
        let package = Package::new("mkr1010-heap", source);
        let said = run_for(200_000, &build(&package, &package.entry()));
        assert_eq!(said, format!("status {status}"), "{name}");
    }
}

/// The first vector is the top of the stack, which is lowest in memory.
#[test]
fn keeps_only_the_stack_calls_need() {
    let stack_bytes = |name: &str| {
        let source = HEAP_PROGRAMS
            .iter()
            .find_map(|&(at, _, source)| (at == name).then_some(source))
            .unwrap();
        let package = Package::new("mkr1010-stack", source);
        let image = std::fs::read(build(&package, &package.entry())).unwrap();
        u32::from_le_bytes(image[..4].try_into().unwrap()) - 0x2000_0000
    };
    assert!(stack_bytes("lists") < 256);
    // Releasing a list of lists can recur, so a quarter is kept for it.
    assert_eq!(stack_bytes("churn") / 1024, 7);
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
