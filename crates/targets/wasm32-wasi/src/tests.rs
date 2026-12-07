//! Tests of the limits specific to this target. The conformance cases and
//! size baselines are shared.
use faun_core::programs;
use faun_core::targets::Target;

use crate::Wasm32Wasi;
use shared::{EXIT_ZERO, bytes, execute, narrow, read, status, wide};

use faun_core as backend_core;
#[path = "../../../core/tests/support/faun.rs"]
mod faun;

#[path = "../../../core/tests/support/backend.rs"]
mod shared;

const TARGET: Wasm32Wasi = Wasm32Wasi;
const RUNNER: Option<&str> = Some("wasmtime");

#[test]
fn accepts_fixed_widths_up_to_32_bits() {
    assert!(TARGET.accepts(&wide(70_000)).is_ok());
    assert!(TARGET.accepts(&wide(4)).is_ok());
    assert!(TARGET.accepts(&narrow(32)).is_ok());
    let error = TARGET.accepts(&narrow(33)).unwrap_err();
    assert!(
        error.contains("requires a single 32-bit word here, but this value needs 33 bits"),
        "{error}"
    );
}

/// `proc_exit(0)` at the end of the entry needs no import, memory or data.
#[test]
fn zero_exit_compiles_like_empty_program() {
    assert_eq!(execute(&programs::empty()).1, "");
    let written = read(EXIT_ZERO).expect("a program");
    assert_eq!(bytes(&written), bytes(&programs::empty()));
}

#[test]
fn runs_multivalue_function_and_region_abis() {
    assert_eq!(status(&programs::abi::function(7, 3)), 0);
    for kind in [
        programs::abi::Transfer::If,
        programs::abi::Transfer::LoopState,
        programs::abi::Transfer::LoopResults,
    ] {
        assert_eq!(status(&programs::abi::region(kind, 3)), 0);
    }
}

/// Each bit count is one instruction at any width up to the word's width.
/// A 64-bit word is counted one half at a time.
#[test]
fn counts_bits_one_word_at_a_time() {
    use faun_core::ir::{Function, Op};
    for (word, bits) in [("U8", 8), ("U16", 16), ("U32", 32), ("U64", 32)] {
        for method in ["count_ones", "trailing_zeros", "leading_zeros"] {
            let source = format!(
                "import std.host {{Host}}

                 main! : Host => []
                 main!(host) -> host.exit!(U8.of_nat({word}.of_nat(host.argument_count).{method}()))"
            );
            let prepared = TARGET
                .prepare(&faun::lower(&source, &TARGET).unwrap())
                .unwrap();
            let widths: Vec<u16> = prepared
                .functions()
                .iter()
                .filter_map(Function::body)
                .flat_map(|body| prepared.every(body))
                .filter_map(|op| match op {
                    Op::Count { count, .. } => Some(count.bits),
                    _ => None,
                })
                .collect();
            let halves = if word == "U64" { 2 } else { 1 };
            assert_eq!(widths, vec![bits; halves], "{word}.{method}");
        }
    }
}

/// A program leaving with how many checks of `float` hold of three, seven
/// and a NaN, none known before it runs. Each pattern is this host's.
fn float_checks(float: &str, patterns: [u64; 5]) -> String {
    let [sum, difference, product, quotient, root] = patterns;
    format!(
        "import std.host {{Host}}

         count : Bool -> Nat
         count(True) -> 1
         count(False) -> 0

         checks : ({float}, {float}, {float}) -> Nat
         checks(a, b, nan) ->
           count(a.add(b).to_bits().to_nat() == {sum})
           + count(a.sub(b).to_bits().to_nat() == {difference})
           + count(a.mul(b).to_bits().to_nat() == {product})
           + count(a.div(b).to_bits().to_nat() == {quotient})
           + count(a.sqrt().to_bits().to_nat() == {root})
           + count(a < b) + count(!(b < a)) + count(a <= a)
           + count(a < nan) + count(!(nan < a))
           + count(a.partial_cmp(b) == Ok(Lt))
           + count(a.partial_cmp(nan) == Err(Unordered))
           + steps(a, 5) + steps(a.sub(a), 9) + steps(nan, 2)

         steps : ({float}, Nat) -> Nat
         steps(x, left) -> (
           if (4.0 - x * x).sign_bit() return left
           if left == 0 return 7
           steps(x + 0.5, left - 1)
         )

         from : Nat -> Nat
         from(n) -> (
           zero = {float}.of_nat(n).sub({float}.of_nat(n))
           checks({float}.of_nat(n + 2), {float}.of_nat(n + 6), zero.div(zero))
         )

         main! : Host => []
         main!(host) -> host.exit!(U8.of_nat(from(host.argument_count)))"
    )
}

const FLOAT_CHECKS: i32 = 12 + 5 + 4 + 7;

fn prepared_ops(prepared: &faun_core::ir::Program) -> impl Iterator<Item = &faun_core::ir::Op> {
    prepared
        .functions()
        .iter()
        .filter_map(faun_core::ir::Function::body)
        .flat_map(|body| prepared.every(body))
}

#[test]
fn computes_binary32_in_a_word() {
    use faun_core::ir::{Op, Relation};
    let (a, b) = (3.0f32, 7.0f32);
    let patterns = [a + b, a - b, a * b, a / b, a.sqrt()].map(|x| u64::from(x.to_bits()));
    let lowered = faun::lower(&float_checks("F32", patterns), &TARGET).unwrap();
    let prepared = TARGET.prepare(&lowered).unwrap();
    assert_eq!(status(&prepared), FLOAT_CHECKS);
    assert!(prepared_ops(&prepared).any(|op| matches!(op, Op::Float { .. })));
    let is_float_order = |op: &Op| {
        let Op::Compare { relation, .. } = op else {
            return false;
        };
        matches!(relation, Relation::FloatNotAbove(_))
    };
    assert!(prepared_ops(&prepared).any(is_float_order));
}

fn binary64_checks() -> faun_core::ir::Program {
    let (a, b) = (3.0f64, 7.0f64);
    let patterns = [a + b, a - b, a * b, a / b, a.sqrt()].map(f64::to_bits);
    let lowered = faun::lower(&float_checks("F64", patterns), &TARGET).unwrap();
    TARGET.prepare(&lowered).unwrap()
}

/// A binary64 pattern is two words, so each operation is a routine the
/// target writes where it is called.
#[test]
fn computes_binary64_by_routines() {
    use faun_core::ir::Op;
    let prepared = binary64_checks();
    assert_eq!(status(&prepared), FLOAT_CHECKS);
    for routine in faun_core::platform::WideFloat::ALL {
        let calls_routine = |op: &Op| {
            let Op::Call { function, .. } = *op else {
                return false;
            };
            let symbol = prepared.function(function).external();
            symbol.map(|symbol| prepared.name(symbol)) == Some(routine.name())
        };
        assert!(
            prepared_ops(&prepared).any(calls_routine),
            "{}",
            routine.name()
        );
    }
}

/// The loop in `steps` adds to a pattern each time round, so it carries
/// the pattern in one `f64` local, not as two words.
#[test]
fn loop_carries_binary64_whole() {
    use faun_core::ir::Op;
    let prepared = binary64_checks();
    let held = crate::doubles::Doubles::of(&prepared);
    let carries_whole = |op: &Op| {
        let Op::Loop { body, .. } = *op else {
            return false;
        };
        let params = prepared.values(prepared.region(body).params);
        params.iter().any(|&param| held.half(param).is_some())
    };
    assert!(prepared_ops(&prepared).any(carries_whole));
}
