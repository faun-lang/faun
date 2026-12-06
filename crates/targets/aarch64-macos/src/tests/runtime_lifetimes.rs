use super::RUNNER;
use faun_core::{ir, targets};

#[path = "../../../../core/tests/support/runtime_lifetimes.rs"]
mod fixture;

#[test]
fn nested_loops_reuse_tiny_heap() {
    for exit in [fixture::NestedExit::Break, fixture::NestedExit::EarlyReturn] {
        fixture::check(&crate::Aarch64Macos, RUNNER, exit);
    }
}
