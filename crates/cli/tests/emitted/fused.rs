use barb::float::Operation;

use crate::support::emitted::{Emitted, Pattern, Stage};

const FUSED: &str = "
    main!(host) -> (
      args = host.args!()
      x = F64.round_of_nat(args.size())
      args = host.args!()
      y = F32.round_of_nat(args.size())
      host.println!(x.fma(x, x).inspect())
      host.println!(y.fma(y, y).inspect())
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
fn fma_asks_the_processor_at_x86_64_v1() {
    let emitted = Emitted::of_level(Stage::Target, "x86-64-v1", FUSED);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::Float(Operation::Fma)), 2, "{main:?}");
    assert_eq!(main.calls("fma_available"), 2, "{main:?}");
    assert_eq!(main.calls("F64.fma") + main.calls("F32.fma"), 2, "{main:?}");
}

/// From x86-64-v3, the default, every processor has FMA3, so nothing is
/// asked.
#[test]
fn fma_is_one_instruction_from_x86_64_v3() {
    for emitted in [
        Emitted::of(Stage::Target, FUSED),
        Emitted::of_level(Stage::Target, "x86-64-v3", FUSED),
    ] {
        assert_eq!(emitted.count(Pattern::Float(Operation::Fma)), 2);
        assert_eq!(emitted.calls("fma_available"), 0);
        assert!(!emitted.has("F64.fma") && !emitted.has("F32.fma"));
    }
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

const PRODUCT_ERROR: &str = "
    main!(host) -> (
      args = host.args!()
      x = F64.round_of_nat(args.size()) * 0.1
      host.println!((x * x).inspect())
      host.println!(x.product_error(x).inspect())
      host.exit!(0)
    )
";

/// Where `fma` is one instruction, a product's error is the product and a
/// fused multiply-subtract of it; `x * x` is the other product.
#[test]
fn product_error_is_two_instructions_with_fma() {
    for emitted in [
        Emitted::of_target(Stage::Target, "aarch64-macos", PRODUCT_ERROR),
        Emitted::of(Stage::Target, PRODUCT_ERROR),
    ] {
        let main = emitted.function("main!");
        assert_eq!(main.count(Pattern::Float(Operation::MulSub)), 1, "{main:?}");
        assert_eq!(main.count(Pattern::Float(Operation::Mul)), 2, "{main:?}");
        assert_eq!(main.calls("fma_available"), 0, "{main:?}");
        assert!(!emitted.has("F64.product_error"));
    }
}

/// Below x86-64-v3 a product's error asks what the start found, as `fma`
/// does. Without FMA3 it is Dekker's product, inline, and the definition
/// runs only past Dekker's range.
#[test]
fn product_error_asks_the_processor_below_x86_64_v3() {
    let emitted = Emitted::of_level(Stage::Target, "x86-64-v1", PRODUCT_ERROR);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::Float(Operation::MulSub)), 1, "{main:?}");
    assert_eq!(main.calls("fma_available"), 1, "{main:?}");
    assert_eq!(main.calls("F64.product_error"), 1, "{main:?}");
}

/// wasm32 has no fused multiply-add, so a product's error is Dekker's
/// product, inline, and the definition runs only past Dekker's range.
#[test]
fn product_error_is_dekker_on_wasm32() {
    let emitted = Emitted::of_target(Stage::Target, "wasm32-wasi", PRODUCT_ERROR);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::Float(Operation::MulSub)), 0, "{main:?}");
    assert_eq!(main.calls("fma_available"), 0, "{main:?}");
    assert_eq!(main.calls("F64.product_error"), 1, "{main:?}");
    assert!(main.calls("f64.mul") >= 5, "{main:?}");
}
