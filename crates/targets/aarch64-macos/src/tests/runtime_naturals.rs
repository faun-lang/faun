use super::{RUNNER, faun};

include!("../../../../machine/tests/support/runtime_naturals.rs");

#[test]
fn compares_source_naturals_before_exit() {
    source_check(&crate::Aarch64Macos, RUNNER);
}

#[test]
fn runtime_naturals_write_all_result_bytes() {
    check(&crate::Aarch64Macos, RUNNER);
}
