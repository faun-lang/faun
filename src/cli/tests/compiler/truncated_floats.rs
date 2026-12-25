//! Tests the integer part of a float on targets that convert it with an
//! instruction.
//!
//! The instruction handles values below 2^63 and the definition handles larger
//! ones. Both must give the exact integer that the standard defines, at every
//! edge of the range.

use std::fmt::Write as _;

use num_bigint::BigInt;

use crate::support::{self, Package};

/// Returns the integer part of a pattern of `bits` bits, rounded toward zero.
/// As the standard defines it, the result is exact, and is `NotFinite` for an
/// infinity or a NaN.
fn integer_part(pattern: u64, bits: u32) -> String {
    let (precision, field_bits) = if bits == 32 { (23, 8) } else { (52, 11) };
    let field_max = (1 << field_bits) - 1;
    let field = (pattern >> precision) & field_max;
    if field == field_max {
        return "NotFinite".to_owned();
    }
    let negative = pattern >> (bits - 1) & 1 == 1;
    let fraction = pattern & ((1 << precision) - 1);
    let (mantissa, field) = if field == 0 {
        (fraction, 1)
    } else {
        (fraction | 1 << precision, field)
    };
    let exponent_bias = (1 << (field_bits - 1)) - 1;
    let offset = i64::from(exponent_bias + precision);
    let shift = i64::try_from(field).unwrap() - offset;
    let magnitude = if shift >= 0 {
        BigInt::from(mantissa) << usize::try_from(shift).unwrap()
    } else {
        BigInt::from(mantissa) >> usize::try_from(-shift).unwrap()
    };
    (if negative { -magnitude } else { magnitude }).to_string()
}

/// Returns patterns at the edges, each with both signs, and patterns from a
/// fixed pseudorandom sequence.
///
/// The edges are zeros, subnormals, a half, one, 2^31, 2^63 and 2^64 with their
/// neighbours, the greatest finite values, the infinities and NaNs.
fn patterns(bits: u32) -> Vec<u64> {
    let one: u64 = if bits == 32 {
        0x3F80_0000
    } else {
        0x3FF0_0000_0000_0000
    };
    let unit = if bits == 32 { 1 << 23 } else { 1 << 52 };
    let sign = 1 << (bits - 1);
    let mut found = vec![0, 1, unit - 1, unit, sign - 1];
    for power in [0, 31, 52, 53, 62, 63, 64, 100, 127] {
        let pattern = one + power * unit;
        found.extend([pattern - 1, pattern, pattern + 1]);
    }
    // A half, and the greatest pattern below one.
    found.extend([one - unit, one - 1]);
    let infinity = if bits == 32 {
        0x7F80_0000
    } else {
        0x7FF0_0000_0000_0000
    };
    found.extend([infinity - 1, infinity, infinity + 1, infinity | unit >> 1]);
    let mut state: u64 = 0x2545_F491_4F6C_DD1D;
    for _ in 0..200 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        found.push(if bits == 32 { state >> 32 } else { state });
        // A value from 1 up to 2^64. This is on both sides of 2^63, where the
        // definition takes over from the instruction.
        let near = one + (state >> 58) * unit + (state & (unit - 1));
        found.push(near);
    }
    let signed: Vec<_> = found.iter().map(|&pattern| pattern | sign).collect();
    found.extend(signed);
    found
}

/// Returns a program that prints the integer part of each pattern, and what it
/// should print. The program adds its argument count less one, which is zero,
/// to each pattern so that nothing is folded.
fn program() -> (Package, String) {
    let mut source = String::from(
        "
        show : Result(Int, [NotFinite]) -> Str
        show(Ok(n)) -> n.inspect()
        show(Error(NotFinite)) -> \"NotFinite\"

        main!(host) -> (
          zero = host.args!().size() - 1
        ",
    );
    let mut expected = String::new();
    for (float, word, bits) in [("F32", "U32", 32), ("F64", "U64", 64)] {
        let listed: Vec<_> = patterns(bits).iter().map(u64::to_string).collect();
        writeln!(
            source,
            "  [{}].each!(|p| host.println!(show({float}.of_bits({word}.wrap(p + zero)).integer_part())))",
            listed.join(", ")
        )
        .unwrap();
        for pattern in patterns(bits) {
            writeln!(expected, "{}", integer_part(pattern, bits)).unwrap();
        }
    }
    source.push_str("  host.exit!(0)\n)\n");
    (Package::new("truncated-floats", &source), expected)
}

#[test]
fn integer_parts_are_exact_at_every_edge() {
    let (package, expected) = program();
    let emitted = support::faun(&["emit", "target"], &package.entry(), &[], b"");
    assert!(
        emitted.stdout.contains("binary32 truncate")
            && emitted.stdout.contains("binary64 truncate"),
        "x86-64 converts with its instruction"
    );
    for run in support::runs_with_baseline(&["x86_64-linux"]) {
        let ran = support::faun(&run, &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(0), "{run:?}: {}", ran.stderr);
        assert!(
            ran.stdout == expected,
            "{run:?} differs from the definition"
        );
    }
    let evaluated = package.compile().run(b"");
    assert!(
        evaluated.written == expected,
        "machine IR's evaluation differs"
    );
}

/// Range analysis gives the pattern of a small float a bound. That bound is
/// below the mask that clears the sign, so the class of the pattern can't hold
/// the mask.
#[test]
fn converts_a_float_with_a_bounded_pattern() {
    let package = Package::new(
        "truncated-bounded-float",
        "
        main!(host) -> (
          small = host.args!().size() % 3
          host.println!(\"${F32.from_nat(small)}\")
          host.exit!(0)
        )
        ",
    );
    for run in support::runs_with_baseline(&["x86_64-linux"]) {
        let ran = support::faun(&run, &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(0), "{run:?}: {}", ran.stderr);
        assert_eq!(ran.stdout, "Ok(1.0)\n");
    }
}

/// A target without the instruction runs the definition.
#[test]
fn targets_without_the_instruction_run_the_definition() {
    let (package, _) = program();
    for target in ["wasm32-wasi", "aarch64-macos", "mos6502-sim65"] {
        let emitted = support::faun(
            &["emit", "target", "--target", target],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(emitted.status, Some(0), "{target}: {}", emitted.stderr);
        assert!(!emitted.stdout.contains("truncate "), "{target}");
    }
}
