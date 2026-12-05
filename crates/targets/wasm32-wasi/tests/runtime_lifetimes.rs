use faun_core::{ir, targets};

#[path = "../../../core/tests/support/runtime_lifetimes.rs"]
mod fixture;

/// The full natural result survives, not only its low exit byte.
#[test]
fn nested_loops_reuse_tiny_heap() {
    for early_return in [false, true] {
        fixture::check(
            &faun_wasm32_wasi::Wasm32Wasi,
            Some("wasmtime"),
            early_return,
        );
    }
}
