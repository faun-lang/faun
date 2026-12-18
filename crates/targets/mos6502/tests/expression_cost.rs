//! Baselines for normally optimized source expressions with runtime inputs.
//!
//! Each case reads its count as one more than the bytes on standard input,
//! a read whose cost does not grow with what it reads, rather than counting
//! its arguments: building the list of arguments takes over a thousand
//! cycles for every byte of the command line, the program's own path
//! included, so it would drown what is measured. Each case is measured past
//! a baseline that reads and guards the count the same way and leaves with
//! the count itself: its image's bytes past that one's, and at each count
//! its cycles past that one's. Lower the ratchets when codegen improves, and
//! explain any increase.

use std::fs;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use faun_machine::targets::Target;
use faun_mos6502::Mos6502Sim65;

#[path = "../../../machine/tests/support/expressions.rs"]
mod expressions;
#[path = "../../../machine/tests/support/faun.rs"]
mod faun;

use expressions::{CASES, COUNTS, Case, baseline};

// Case, image bytes past the baseline's, and the most cycles past the
// baseline's over `COUNTS`, rejected inputs included. No branch in the
// baseline crosses a page, so it does not pay for where its code lands; it
// once paid 3 cycles for that, which hid as much of each case's cost, and
// until its read got shorter, 1. A case that pays for one says so. The
// baseline's count, known below 32, leaves as its exit status without being
// taken modulo 256; Carry's and Monus's differences, not seen to be that
// small, are.
const BASELINES: &[(Case, usize, u64)] = &[
    // Bounding the read's length saves the baseline 7 cycles and these 6.
    (Case::Chain, 2, 3),
    // An exit status is a `U8`, so the sum is taken modulo 256 where the arm
    // is not seen to bound it. Narrowing a refined local would save this.
    // A branch in its read crosses a page, at a cycle each time.
    (Case::Shared, 10, 15),
    (Case::ConstantLeft, 2, 3),
    // The guard branches on the count rather than a narrowed copy, and the
    // arm that proves the count small adds at its word width. Narrowing a
    // refined local in its arm would save this.
    (Case::Carry, 50, 61),
    (Case::Monus, 20, 19),
];

#[test]
fn guarded_expressions_within_size_and_cycle_ceilings() {
    assert_eq!(CASES.len(), BASELINES.len());
    let (base_size, base_cycles) = measure(&baseline(), None);
    for (case, &(expected, size, ceiling)) in CASES.into_iter().zip(BASELINES) {
        assert_eq!(case, expected, "baselines must match the corpus");
        let (bytes, cycles) = measure(&case.source(), Some(case));
        let added = bytes.saturating_sub(base_size);
        assert!(added <= size, "{case:?}: {added} bytes, ceiling {size}");
        for ((&argc, cycles), base) in COUNTS.iter().zip(cycles).zip(&base_cycles) {
            let added = cycles.saturating_sub(*base);
            assert!(
                added <= ceiling,
                "{case:?}, argc={argc}: {added} cycles, ceiling {ceiling}"
            );
        }
    }
}

/// The program `source` is, reading its count from standard input in place
/// of its arguments.
fn from_standard_input(source: &str) -> String {
    let arguments = "args = host.args!()\n               count = args.len()";
    assert!(source.contains(arguments), "{source}");
    source.replace(
        arguments,
        "read = host.stdin.read!(64)
               count = if read is Ok(Data(bytes)) then bytes.len() + 1 else 1",
    )
}

/// A program's image size and its cycles at each of `COUNTS`, checking the
/// status each answers: a case its own, the baseline the count while the
/// guard lets it through.
fn measure(source: &str, case: Option<Case>) -> (usize, Vec<u64>) {
    let program = faun::lower(&from_standard_input(source), &Mos6502Sim65)
        .expect("a guarded source expression");
    let image = Mos6502Sim65
        .compile_machine_ir(&program)
        .expect("scalar compilation");
    let dir = std::env::temp_dir().join(format!(
        "faun-expression-cost-{}-{case:?}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("a clock after the epoch")
            .as_nanos()
    ));
    fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("image");
    fs::write(&path, &image).expect("the image");
    let cycles = COUNTS
        .iter()
        .map(|&argc| {
            let (status, cycles) = run(&path, argc);
            let expected = match case {
                Some(case) => case.expected(argc),
                None if argc < 32 => i32::from(argc),
                None => 100,
            };
            assert_eq!(status, expected, "{case:?}, argc={argc}");
            cycles
        })
        .collect();
    fs::remove_dir_all(&dir).expect("the scratch directory to go");
    (image.len(), cycles)
}

/// Run the image with one byte on standard input for each count past the
/// first, as many as the arguments past its name would have been.
fn run(path: &Path, argc: u16) -> (i32, u64) {
    let mut child = Command::new("sim65")
        .arg("-c")
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("sim65 on the path");
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(&vec![b'x'; usize::from(argc - 1)])
        .expect("input for the program");
    let output = child.wait_with_output().expect("the simulator to finish");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let status = output
        .status
        .code()
        .unwrap_or_else(|| panic!("the simulator was signalled: {text}"));
    let cycles = text
        .lines()
        .rev()
        .find_map(|line| line.trim().strip_suffix(" cycles")?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no cycle count in {text:?}"));
    (status, cycles)
}
