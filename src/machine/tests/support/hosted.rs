//! Conformance cases for targets whose programs an operating system or WASI
//! runs, with arguments, floats and selects. `backend.rs` has every target's.

use faun_machine::targets::{Accepted, prepare};
use faun_machine::{ir, programs, targets};

use super::{RUNNER, TARGET, shared};

#[path = "runtime_lifetimes.rs"]
mod runtime_lifetimes;
#[path = "runtime_naturals.rs"]
mod runtime_naturals;

/// Runs `program` as written and as preparation leaves it.
fn check_status(name: &str, program: ir::Program, status: u8) {
    let prepared = prepare(&TARGET, &program)
        .expect("an accepted program")
        .into_program();
    for program in [program, prepared] {
        let expected = (i32::from(status), String::new());
        assert_eq!(shared::execute(&program), expected, "{name}");
    }
}

#[test]
fn runs_frame_programs() {
    for (name, program, status) in programs::frames::all() {
        check_status(name, program, status);
    }
}

#[test]
fn accepts_fixed_widths_up_to_64_bits() {
    assert!(Accepted::by(&TARGET, shared::wide(70_000)).is_ok());
    assert!(Accepted::by(&TARGET, shared::wide(4)).is_ok());
    assert!(Accepted::by(&TARGET, shared::narrow(32)).is_ok());
    assert!(Accepted::by(&TARGET, shared::narrow(33)).is_ok());
    assert!(Accepted::by(&TARGET, shared::narrow(64)).is_ok());
}

/// Choices without a branch.
#[test]
fn runs_select_programs() {
    for (name, program, status) in programs::selects::all() {
        check_status(name, program, status);
    }
}

/// The full natural result survives, not only its low exit byte.
#[test]
fn nested_loops_reuse_tiny_heap() {
    use runtime_lifetimes::NestedExit;
    for exit in [NestedExit::Break, NestedExit::EarlyReturn] {
        runtime_lifetimes::check(&TARGET, RUNNER, exit);
    }
}
