use barb::float::Operation;

use crate::support::emitted::{Emitted, Pattern, Stage};

const FUSED: &str = "
    main!(host) -> (
      x = F64.of_nat(host.args.len())
      y = F32.of_nat(host.args.len())
      host.println!(x.fma(x, x).to_str())
      host.println!(y.fma(y, y).to_str())
      host.exit!(0)
    )
";

#[test]
fn fma_is_one_instruction_on_aarch64() {
    let emitted = Emitted::of_target(Stage::Target, "aarch64-macos", FUSED);
    assert_eq!(emitted.count(Pattern::Float(Operation::Fma)), 2);
    assert_eq!(emitted.calls("fma_available"), 0);
    assert!(!emitted.has("F64.fma") && !emitted.has("F32.fma"));
}

/// FMA3 is past x86-64's baseline, so each call asks what the start found
/// and keeps the definition for a processor without it.
#[test]
fn fma_asks_the_processor_on_x86_64() {
    let emitted = Emitted::of(Stage::Target, FUSED);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::Float(Operation::Fma)), 2, "{main:?}");
    assert_eq!(main.calls("fma_available"), 2, "{main:?}");
    assert_eq!(main.calls("F64.fma") + main.calls("F32.fma"), 2, "{main:?}");
}

/// From x86-64-v3 every processor has FMA3, so nothing is asked.
#[test]
fn fma_is_one_instruction_from_x86_64_v3() {
    let emitted = Emitted::of_level(Stage::Target, "x86-64-v3", FUSED);
    assert_eq!(emitted.count(Pattern::Float(Operation::Fma)), 2);
    assert_eq!(emitted.calls("fma_available"), 0);
    assert!(!emitted.has("F64.fma") && !emitted.has("F32.fma"));
}

/// x86-64-v2 has `popcnt` but not FMA3, so the question stays.
#[test]
fn fma_asks_the_processor_at_x86_64_v2() {
    let emitted = Emitted::of_level(Stage::Target, "x86-64-v2", FUSED);
    assert_eq!(emitted.calls("fma_available"), 2);
}

/// Core wasm has no fused multiply-add, so the definition runs.
#[test]
fn fma_runs_its_definition_on_wasm32() {
    let emitted = Emitted::of_target(Stage::Target, "wasm32-wasi", FUSED);
    assert_eq!(emitted.count(Pattern::Float(Operation::Fma)), 0);
    assert_eq!(emitted.calls("fma_available"), 0);
    assert!(emitted.has("F64.fma") && emitted.has("F32.fma"));
}
