//! Tests of the limits specific to this target. The conformance cases and
//! size baselines are shared.
use faun_machine::programs;
use faun_machine::targets::Target;

use crate::Wasm32Wasi;
use shared::{EXIT_ZERO, bytes, execute, narrow, read, status, wide};

#[path = "../../../machine/tests/support/faun.rs"]
mod faun;

#[path = "../../../machine/tests/support/backend.rs"]
mod shared;

const TARGET: Wasm32Wasi = Wasm32Wasi;
const RUNNER: Option<&str> = Some("wasmtime");

#[test]
fn accepts_fixed_widths_up_to_64_bits() {
    assert!(TARGET.accepts(&wide(70_000)).is_ok());
    assert!(TARGET.accepts(&wide(4)).is_ok());
    assert!(TARGET.accepts(&narrow(32)).is_ok());
    assert!(TARGET.accepts(&narrow(33)).is_ok());
    assert!(TARGET.accepts(&narrow(64)).is_ok());
}

/// `proc_exit(0)` at the end of the entry needs no import, memory or data.
#[test]
fn zero_exit_compiles_like_empty_program() {
    assert_eq!(execute(&programs::empty()).1, "");
    let written = read(EXIT_ZERO).expect("a program");
    assert_eq!(bytes(&written), bytes(&programs::empty()));
}

/// Frame slots, as written and as preparation leaves them.
#[test]
fn runs_frame_programs() {
    for (name, program, status) in programs::frames::all() {
        let prepared = TARGET
            .prepare(&program)
            .expect("a program with frame slots");
        for program in [program, prepared] {
            assert_eq!(
                execute(&program),
                (i32::from(status), String::new()),
                "{name}"
            );
        }
    }
}

/// Choices without a branch, as written and as preparation leaves them.
#[test]
fn runs_select_programs() {
    use programs::selects;
    let mut programs = selects::narrow().to_vec();
    programs.push(("wide numbers", selects::chooses_wide_numbers(), 2));
    programs.push(("frame slots", selects::chooses_frame_slots(), 21));
    for (name, program, status) in programs {
        let prepared = TARGET.prepare(&program).expect("a program that chooses");
        for program in [program, prepared] {
            assert_eq!(
                execute(&program),
                (i32::from(status), String::new()),
                "{name}"
            );
        }
    }
}

/// Slots that run out of room end the program as a deep stack of calls
/// does, which is how the fuzzer and the ratchet recognize one.
#[test]
fn reports_a_deep_stack_of_frame_slots() {
    let dir = std::env::temp_dir().join(format!("faun-deep-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let image = TARGET.emit(&programs::frames::recurses_without_end());
    let path = TARGET
        .write(&image, &dir.join("program"))
        .expect("somewhere to write it");
    let output = std::process::Command::new("wasmtime")
        .arg(&path)
        .output()
        .expect("wasmtime on the path, as in the dev shell");
    std::fs::remove_dir_all(&dir).expect("the scratch directory to go");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("call stack exhausted"), "{said}");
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
    use faun_machine::ir::{Function, Op};
    for (word, bits) in [("U8", 8), ("U16", 16), ("U32", 32), ("U64", 32)] {
        for method in ["count_ones", "trailing_zeros", "leading_zeros"] {
            let source = format!(
                "import std.host {{Host}}

                 main! : Host => []
                 main!(host) -> (
                   args = host.args!()
                   host.exit!(U8.wrap({word}.wrap(args.len()).{method}()))
                 )"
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

/// A program leaving with the last two digits of a fold over a list of
/// `number`, and its reverse after it.
fn folded_list(number: &str) -> String {
    format!(
        "import std.host {{Host}}

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           list = List.range(args.len() + 9).map(|n| {number}.wrap(n * 4000000000))
           doubled = list.concat(list.reverse())
           total = doubled.fold({number}.wrap(1), |sum, x| sum * 31 + x)
           host.exit!(U8.wrap(total.to_nat() % 100))
         )"
    )
}

/// What [`folded_list`] leaves with, whether a value is 64 bits wide, and
/// whether one is loaded or stored eight bytes at once.
fn held(number: &str) -> (i32, bool, bool) {
    use faun_machine::ir::{Op, ValueId, Width};
    let prepared = TARGET
        .prepare(&faun::lower(&folded_list(number), &TARGET).unwrap())
        .unwrap();
    let wide =
        (0..prepared.values_count()).any(|at| prepared.class(ValueId::at(at)).width() == Some(64));
    let accessed_wide = prepared_ops(&prepared).any(|op| {
        matches!(
            op,
            Op::Load {
                width: Width::Bits64,
                ..
            } | Op::Store {
                width: Width::Bits64,
                ..
            }
        )
    });
    (status(&prepared), wide, accessed_wide)
}

/// A `U64` is one value here, and a list holds it in eight bytes read and
/// written at once. A list of `U32` holds words.
#[test]
fn holds_u64_whole() {
    let numbers: Vec<u64> = (0..10).map(|n| n * 4_000_000_000).collect();
    let both = || numbers.iter().chain(numbers.iter().rev());
    let total = both().fold(1u64, |sum, &x| sum.wrapping_mul(31).wrapping_add(x));
    let narrow = both().fold(1u32, |sum, &x| {
        let low = u32::try_from(x & 0xFFFF_FFFF).expect("a low word");
        sum.wrapping_mul(31).wrapping_add(low)
    });
    let status_of = |total: u64| i32::try_from(total % 100).unwrap();
    assert_eq!(held("U64"), (status_of(total), true, true));
    let (status, _, accessed_wide) = held("U32");
    assert_eq!((status, accessed_wide), (status_of(narrow.into()), false));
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
           count(a.add(b).to_bits().to_nat() == {sum}) +
           count(a.sub(b).to_bits().to_nat() == {difference}) +
           count(a.mul(b).to_bits().to_nat() == {product}) +
           count(a.div(b).to_bits().to_nat() == {quotient}) +
           count(a.sqrt().to_bits().to_nat() == {root}) +
           count(a < b) + count(!(b < a)) + count(a <= a) +
           count(a < nan) + count(!(nan < a)) +
           count(a.partial_cmp(b) == Ok(Lt)) +
           count(a.partial_cmp(nan) == Err(Unordered)) +
           steps(a, 5) + steps(a.sub(a), 9) + steps(nan, 2)

         steps : ({float}, Nat) -> Nat
         steps(x, left) -> (
           if (4.0 - x * x).sign_bit() return left
           if left == 0 return 7
           steps(x + 0.5, left - 1)
         )

         from : Nat -> Nat
         from(n) -> (
           zero = {float}.round_of_nat(n).sub({float}.round_of_nat(n))
           checks({float}.round_of_nat(n + 2), {float}.round_of_nat(n + 6), zero.div(zero))
         )

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           host.exit!(U8.wrap(from(args.len())))
         )"
    )
}

const FLOAT_CHECKS: i32 = 12 + 5 + 4 + 7;

fn prepared_ops(
    prepared: &faun_machine::ir::Program,
) -> impl Iterator<Item = &faun_machine::ir::Op> {
    prepared
        .functions()
        .iter()
        .filter_map(faun_machine::ir::Function::body)
        .flat_map(|body| prepared.every(body))
}

#[test]
fn computes_binary32_in_a_word() {
    use faun_machine::ir::{Op, Relation};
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

fn binary64_checks() -> faun_machine::ir::Program {
    let (a, b) = (3.0f64, 7.0f64);
    let patterns = [a + b, a - b, a * b, a / b, a.sqrt()].map(f64::to_bits);
    let lowered = faun::lower(&float_checks("F64", patterns), &TARGET).unwrap();
    TARGET.prepare(&lowered).unwrap()
}

/// A binary64 pattern is wider than a word, so each operation is a routine
/// the target writes where it is called.
#[test]
fn computes_binary64_by_routines() {
    use faun_machine::ir::Op;
    let prepared = binary64_checks();
    assert_eq!(status(&prepared), FLOAT_CHECKS);
    for routine in faun_machine::platform::WideFloat::ALL {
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

/// A pattern only float routines read is held as a float, so a routine
/// takes it as it stands; one the program also reads as a number is not.
#[test]
fn holds_pattern_read_only_by_floats_as_a_float() {
    let code = crate::lower::lower(&binary64_checks());
    assert!(code.bodies.iter().any(|body| body.doubles > 0));
    let code = crate::lower::lower(&programs::empty());
    assert!(code.bodies.iter().all(|body| body.doubles == 0));
}

/// The loop in `steps` adds to a pattern each time round, so it carries
/// the pattern as one 64-bit number, not as two words.
#[test]
fn loop_carries_binary64_whole() {
    use faun_machine::ir::Op;
    let prepared = binary64_checks();
    let carries_whole = |op: &Op| {
        let Op::Loop { body, .. } = *op else {
            return false;
        };
        let params = prepared.values(prepared.region(body).params);
        params
            .iter()
            .any(|&param| prepared.class(param).width() == Some(64))
    };
    assert!(prepared_ops(&prepared).any(carries_whole));
}
