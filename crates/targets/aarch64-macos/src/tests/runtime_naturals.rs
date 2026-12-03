use super::{RUNNER, faun};

include!("../../../../core/tests/support/runtime_naturals.rs");

#[test]
fn source_runtime_naturals_can_be_compared_before_a_bounded_host_effect() {
    source_check(&crate::Aarch64Macos, RUNNER);
}

#[test]
fn runtime_naturals_write_all_result_bytes() {
    check(&crate::Aarch64Macos, RUNNER);
}
