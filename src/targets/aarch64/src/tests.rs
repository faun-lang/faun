//! Runs the shared conformance cases on a Mac.

use crate::Aarch64Macos;

#[path = "../../../machine/tests/support/backend.rs"]
mod shared;

#[path = "../../../machine/tests/support/hosted.rs"]
mod hosted;

const TARGET: Aarch64Macos = Aarch64Macos;
const RUNNER: Option<&str> = None;

#[test]
fn passes_floats_and_words() {
    for (floats, words) in [(1, 0), (8, 8), (10, 2), (2, 10), (13, 11)] {
        let program = faun_machine::programs::abi::floats(floats, words);
        assert_eq!(
            shared::status(&program),
            0,
            "{floats} floats and {words} words"
        );
    }
}
