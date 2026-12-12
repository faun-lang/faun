//! Baselines for normally optimized source expressions with runtime inputs.
//!
//! Sizes include the image header, and cycles include startup, argc, the
//! guard, the expression and exit. These are whole-program costs, not
//! isolated ALU costs. Lower the ratchets when codegen improves, and explain
//! any increase.

use std::fs;
use std::path::Path;
use std::process::Command;

use faun_machine::targets::Target;
use faun_mos6502_sim65::Mos6502Sim65;

#[path = "../../../machine/tests/support/expressions.rs"]
mod expressions;
#[path = "../../../machine/tests/support/faun.rs"]
mod faun;

use expressions::{CASES, COUNTS, Case};

// Case, image bytes, maximum cycles over `COUNTS` with rejected inputs.
const BASELINES: &[(Case, usize, u64)] = &[
    (Case::Chain, 55, 46),
    // An exit status is a `U8`, so the sum is taken modulo 256 where the arm
    // is not seen to bound it. Narrowing a refined local would save this.
    (Case::Shared, 63, 58),
    (Case::ConstantLeft, 55, 46),
    // The guard branches on the count rather than a narrowed copy, and the
    // arm that proves the count small adds at its word width. Narrowing a
    // refined local in its arm would save this.
    (Case::Carry, 101, 103),
    (Case::Monus, 73, 64),
];

#[test]
fn guarded_expressions_within_size_and_cycle_ceilings() {
    assert_eq!(CASES.len(), BASELINES.len());
    for (case, &(expected, size, ceiling)) in CASES.into_iter().zip(BASELINES) {
        assert_eq!(case, expected, "baselines must match the corpus");
        measure(case, size, ceiling);
    }
}

fn measure(case: Case, size: usize, ceiling: u64) {
    let program = faun::lower(&case.source(), &Mos6502Sim65).expect("a guarded source expression");
    let image = Mos6502Sim65
        .compile_machine_ir(&program)
        .expect("scalar compilation");
    assert!(
        image.len() <= size,
        "{case:?}: {} bytes, ceiling {size}",
        image.len()
    );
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

    for &argc in COUNTS {
        let (status, cycles) = run(&path, argc);
        assert_eq!(status, case.expected(argc), "{case:?}, argc={argc}");
        assert!(
            cycles <= ceiling,
            "{case:?}, argc={argc}: {cycles} cycles, ceiling {ceiling}"
        );
    }
    fs::remove_dir_all(&dir).expect("the scratch directory to go");
}

fn run(path: &Path, argc: u16) -> (i32, u64) {
    let output = Command::new("sim65")
        .arg("-c")
        .arg(path)
        .args((1..argc).map(|_| "dummy"))
        .output()
        .expect("sim65 on the path");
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
