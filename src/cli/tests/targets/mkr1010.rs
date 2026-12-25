//! Tests of the Arduino MKR `WiFi` 1010 target, through the `faun` command and
//! on the emulated board in the target's crate.

use crate::support::Package;
use std::path::{Path, PathBuf};
use std::process::Command;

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
    run_changing(milliseconds, &[], image)
}

/// Each change is a time in milliseconds, a pin and its new level. For example,
/// `250:d0=1` sets pin D0 high after 250 milliseconds.
fn run_changing(milliseconds: u32, changes: &[&str], image: &Path) -> String {
    let board = Path::new(env!("CARGO_MANIFEST_DIR")).join("../targets/armv6m/board.py");
    let output = Command::new("python3")
        .arg(board)
        .args(["--for", &milliseconds.to_string()])
        .args(changes.iter().flat_map(|change| ["--set", change]))
        .arg(image)
        .output()
        .expect("python3 on the path");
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
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/mkr1010/blink.fn");
    let said = run_for(1150, &build(&package, &example));
    let expected = "0 led on; 100 led off; 200 led on; 300 led off; 1000 led on; 1100 led off; ";
    assert!(said.starts_with(expected), "{said}");
}

/// The five waits are one millisecond for the pin's pull to settle, one wait
/// for each of the three changes, and a last one that hasn't ended.
#[test]
fn button_lights_led_and_sleeps_between() {
    let package = Package::new("mkr1010-button", "main!(host) -> host.exit!(0)");
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/mkr1010/button.fn");
    let changes = ["100:d0=0", "250:d0=1", "600:d0=0"];
    assert_eq!(
        run_changing(60_000, &changes, &build(&package, &example)),
        "100 led on; 250 led off; 600 led on; running, 5 waits"
    );
}

/// Pin D1 changes while the program is asleep in `sleep!`, before it waits for
/// the pin. Each of the two changes is returned once, and then the time.
#[test]
fn waits_keep_changes_and_return_each_once() {
    let package = Package::new(
        "mkr1010-waits",
        "import faun.host {Pull.*, Source.*}

        waits!(host, first, second, left, seen) -> (
          one = host.wait!([Changed(first, 1), Changed(second, 2), After(Duration.of_milliseconds(50), 3)])
          if left == 0 then seen * 4 + one else waits!(host, first, second, left - 1, seen * 4 + one)
        )

        main!(host) -> (
          first = host.pins.a2.input!(Down)
          second = host.pins.d1.input!(Up)
          host.timer.sleep!(Duration.of_milliseconds(20))
          seen = waits!(host, first, second, 2, 0)
          host.exit!(U8.wrap(seen))
        )",
    );
    let image = build(&package, &package.entry());
    // The waits return 2 for pin D1, 1 for pin A2 and 3 for the time. In base
    // four, `213` is 39.
    assert_eq!(
        run_changing(5000, &["10:d1=0", "40:a2=1"], &image),
        "status 39"
    );
    assert_eq!(run_changing(5000, &[], &image), "status 63");
}

/// Nothing is connected, so the pin follows its pull. The output register
/// chooses the direction of the pull.
#[test]
fn pull_moves_unconnected_pin() {
    let package = Package::new("mkr1010-pull", PULL);
    assert_eq!(
        run_for(5000, &build(&package, &package.entry())),
        "status 123"
    );
}

const PULL: &str = "import faun.host {Pull.*, Source.*}

    tried!(host, pin) -> (
      drive = pin.output!()
      level = pin.input!(Up)
      before = level.is_high!()
      drive.low!()
      woken = host.wait!([Changed(level, True), After(Duration.of_milliseconds(100), False)])
      after = level.is_high!()
      if before & woken & !after then 1 else 0
    )

    main!(host) -> (
      pins = host.pins
      a = tried!(host, pins.d0)
      b = tried!(host, pins.d1)
      c = tried!(host, pins.d4)
      d = tried!(host, pins.d5)
      e = tried!(host, pins.d7)
      f = tried!(host, pins.d8)
      g = tried!(host, pins.a1)
      h = tried!(host, pins.a2)
      host.exit!(U8.wrap(115 + a + b + c + d + e + f + g + h))
    )";

/// The sleep keeps the compiler from evaluating the loop itself.
#[test]
fn exits_with_computed_status() {
    let package = Package::new(
        "mkr1010-status",
        "import faun.host {Timer}

        collatz! : (Timer, U32, U32) => U32
        collatz!(_, 1, steps) -> steps
        collatz!(timer, n, steps) -> (
          timer.sleep!(Duration.of_milliseconds(1))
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
          timer.sleep!(Duration.of_milliseconds(1))
          if n == 0 then kept else build!(timer, n - 1, [n * n, *kept])
        )

        main!(host) -> (
          squares = build!(host.timer, 100, [])
          kept = squares.map(|n| n + 1).keep_if(|n| n % 3 == 0)
          host.exit!(U8.wrap(kept.sum() + squares.reverse().size()))
        )",
    ),
    // This program copies bytes from and to addresses that no word can be
    // loaded from.
    (
        "unaligned bytes",
        52,
        "start : List(U8)
        start = List.range(40).map(|n| U8.wrap(n * 7))

        shift!(timer, n, bytes) -> (
          timer.sleep!(Duration.of_milliseconds(1))
          if n == 0 then bytes else shift!(timer, n - 1, bytes.drop(1).concat(bytes.keep(9)).keep(40))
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
          timer.sleep!(Duration.of_milliseconds(1))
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
          timer.sleep!(Duration.of_milliseconds(1))
          if n == 0 then acc else fact!(timer, n - 1, acc * n)
        )

        main!(host) -> (
          big = fact!(host.timer, 60, 1)
          host.exit!(U8.wrap(big.inspect().to_utf8().map(|b| b.to_nat() - 48).sum()))
        )",
    ),
    // The program allocates far more in total than the board has, so blocks
    // must be reused.
    (
        "churn",
        135,
        "turn!(timer, n, kept) -> (
          timer.sleep!(Duration.of_milliseconds(1))
          next = List.range(n % 37).map(|k| k * n)
          if n == 0 then kept else turn!(timer, n - 1, [next, *kept].keep(20))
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
          timer.sleep!(Duration.of_milliseconds(1))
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

/// The first vector is the address of the top of the stack. The stack is at the
/// bottom of memory, so that address gives its size.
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
    // A list of lists is given up by a routine of its own. That routine never
    // calls itself, directly or through another, so it needs only the stack of
    // a fixed chain of calls.
    assert!(stack_bytes("churn") < 256, "{}", stack_bytes("churn"));
}

/// `host.bus` treats an address in the program's own memory as the address of a
/// device. These two become registers of the light's pin.
#[test]
fn bus_reaches_only_devices() {
    let package = Package::new(
        "mkr1010-bus",
        "main!(host) -> (
          host.bus.write32!(0x01004408, 0x100000)
          host.bus.write32!(0x01004418, 0x100000)
          host.exit!(7)
        )",
    );
    assert_eq!(
        run_for(1000, &build(&package, &package.entry())),
        "0 led on; status 7"
    );
}
