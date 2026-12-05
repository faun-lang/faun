use super::RUNNER;
use faun_core::{ir, targets};

#[path = "../../../../core/tests/support/runtime_lifetimes.rs"]
mod fixture;

#[test]
fn nested_loops_reuse_tiny_heap() {
    for early_return in [false, true] {
        fixture::check(&crate::Aarch64Macos, RUNNER, early_return);
    }
}
