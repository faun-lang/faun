use faun_machine::{ir, targets};

#[path = "../../../machine/tests/support/runtime_lifetimes.rs"]
mod fixture;

/// The full natural result survives, not only its low exit byte.
#[test]
fn nested_loops_reuse_tiny_heap() {
    for exit in [fixture::NestedExit::Break, fixture::NestedExit::EarlyReturn] {
        fixture::check(&faun_wasm32_wasi::Wasm32Wasi, Some("wasmtime"), exit);
    }
}
