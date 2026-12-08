//! The shared conformance cases, run on a Mac.
use crate::Aarch64Macos;

use faun_core as backend_core;
#[path = "../../../core/tests/support/faun.rs"]
mod faun;

#[path = "../../../core/tests/support/backend.rs"]
mod shared;

const TARGET: Aarch64Macos = Aarch64Macos;
const RUNNER: Option<&str> = option_env!("FAUN_AARCH64_RUNNER");

mod runtime_lifetimes;
mod runtime_naturals;

/// Frame slots, as written and as preparation leaves them.
#[test]
fn runs_frame_programs() {
    use faun_core::targets::Target as _;
    for (name, program, status) in faun_core::programs::frames::all() {
        let prepared = TARGET
            .prepare(&program)
            .expect("a program with frame slots");
        for program in [program, prepared] {
            let expected = (i32::from(status), String::new());
            assert_eq!(shared::execute(&program), expected, "{name}");
        }
    }
}

/// Choices without a branch, as written and as preparation leaves them.
#[test]
fn runs_select_programs() {
    use faun_core::programs::selects;
    use faun_core::targets::Target as _;
    let mut programs = selects::narrow().to_vec();
    programs.push(("wide numbers", selects::chooses_wide_numbers(), 2));
    programs.push(("frame slots", selects::chooses_frame_slots(), 21));
    for (name, program, status) in programs {
        let prepared = TARGET.prepare(&program).expect("a program that chooses");
        for program in [program, prepared] {
            let expected = (i32::from(status), String::new());
            assert_eq!(shared::execute(&program), expected, "{name}");
        }
    }
}
