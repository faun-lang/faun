//! Tests rounding a float to an integer value, which some targets do with an
//! instruction.
//!
//! The instruction and the definition must return the same bits for each
//! rounding rule, at every edge of the range.

use std::fmt::Write as _;

use crate::support::{self, Package};

const RULES: [&str; 4] = ["round_even", "floor", "ceil", "truncate"];

/// Returns the pattern that `rule` gives for a pattern of `bits` bits, computed
/// with Rust's floats. Every NaN becomes the pattern that `to_bits` gives it.
fn rounded(rule: &str, pattern: u64, bits: u32) -> u64 {
    let wide = |x: f64| match rule {
        "round_even" => x.round_ties_even(),
        "floor" => x.floor(),
        "ceil" => x.ceil(),
        _ => x.trunc(),
    };
    let narrow = |x: f32| match rule {
        "round_even" => x.round_ties_even(),
        "floor" => x.floor(),
        "ceil" => x.ceil(),
        _ => x.trunc(),
    };
    if bits == 32 {
        let result = narrow(f32::from_bits(u32::try_from(pattern).unwrap()));
        if result.is_nan() {
            0x7FC0_0000
        } else {
            u64::from(result.to_bits())
        }
    } else {
        let result = wide(f64::from_bits(pattern));
        if result.is_nan() {
            0x7FF8_0000_0000_0000
        } else {
            result.to_bits()
        }
    }
}

/// Returns 400 patterns from a fixed pseudorandom sequence. Half of them can be
/// any pattern. The other half are values from 1 up to 2^64, and the smaller of
/// those still have a fraction.
fn walk(bits: u32, one: u64, unit: u64) -> Vec<u64> {
    let mut found = Vec::new();
    let mut state: u64 = 0x2545_F491_4F6C_DD1D;
    for _ in 0..200 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        found.push(if bits == 32 { state >> 32 } else { state });
        found.push(one + (state >> 58) * unit + (state & (unit - 1)));
    }
    found
}

/// Returns patterns at the edges, each with both signs, and the patterns of
/// `walk`.
///
/// The edges are zeros, subnormals, the halves around the small integers, the
/// last values with a fraction, the greatest finite values, the infinities and
/// NaNs.
fn patterns(bits: u32) -> Vec<u64> {
    let (one, precision): (u64, u64) = if bits == 32 {
        (0x3F80_0000, 23)
    } else {
        (0x3FF0_0000_0000_0000, 52)
    };
    let unit: u64 = 1 << precision;
    let sign = 1 << (bits - 1);
    let mut found = vec![0, 1, unit - 1, unit];
    // 0.5, 1.5, 2.5 and 3.5, then powers of two up to past the last value with
    // a fraction. The patterns on both sides of each are added too.
    let halves = [
        unit.wrapping_neg(),
        unit / 2,
        unit + unit / 4,
        unit + unit * 3 / 4,
    ];
    let powers = [
        0,
        1,
        precision - 1,
        precision,
        precision + 1,
        62,
        63,
        64,
        100,
    ];
    for offset in halves.into_iter().chain(powers.map(|power| power * unit)) {
        let pattern = one.wrapping_add(offset);
        found.extend([pattern - 1, pattern, pattern + 1]);
    }
    let infinity = if bits == 32 {
        0x7F80_0000
    } else {
        0x7FF0_0000_0000_0000
    };
    found.extend([infinity - 1, infinity, infinity + 1, infinity | unit >> 1]);
    found.extend(walk(bits, one, unit));
    let signed: Vec<_> = found.iter().map(|&pattern| pattern | sign).collect();
    found.extend(signed);
    found
}

/// Returns a program that prints each pattern rounded by each rule, and what it
/// should print. The program adds its argument count less one, which is zero,
/// to each pattern so that nothing is folded.
fn program() -> (Package, String) {
    let mut source = String::from(
        "
        main!(host) -> (
          zero = host.args!().size() - 1
        ",
    );
    let mut expected = String::new();
    for (float, word, bits) in [("F32", "U32", 32), ("F64", "U64", 64)] {
        let listed: Vec<_> = patterns(bits).iter().map(u64::to_string).collect();
        for rule in RULES {
            writeln!(
                source,
                "  [{}].each!(|p| (
                    x = {float}.of_bits({word}.wrap(p + zero)).{rule}()
                    host.println!(x.to_bits().inspect())
                  ))",
                listed.join(", ")
            )
            .unwrap();
            for pattern in patterns(bits) {
                writeln!(expected, "{}", rounded(rule, pattern, bits)).unwrap();
            }
        }
    }
    source.push_str("  host.exit!(0)\n)\n");
    (Package::new("integral-floats", &source), expected)
}

#[test]
fn integral_values_match_the_definition_at_every_edge() {
    let (package, expected) = program();
    let emitted = support::faun(&["emit", "target"], &package.entry(), &[], b"");
    for rule in RULES {
        assert!(
            emitted.stdout.contains(&format!("binary32 {rule}"))
                && emitted.stdout.contains(&format!("binary64 {rule}")),
            "x86-64 rounds with its instruction: {rule}"
        );
    }
    for run in support::runs_with_baseline(&["x86_64-linux"]) {
        let ran = support::faun(&run, &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(0), "{run:?}: {}", ran.stderr);
        assert!(
            ran.stdout == expected,
            "{run:?} differs from the host's rounding"
        );
    }
    let evaluated = package.compile().run(b"");
    assert!(
        evaluated.written == expected,
        "machine IR's evaluation differs"
    );
}

/// A target without the instruction runs the definition. So does x86-64 below
/// the level that has the instruction.
#[test]
fn targets_without_the_instruction_run_the_definition() {
    let (package, _) = program();
    let targets = [
        vec!["--target", "wasm32-wasi"],
        vec!["--target", "aarch64-macos"],
        vec!["--target", "mos6502-sim65"],
        vec!["--target", "x86_64-linux", "--level", "x86-64-v1"],
    ];
    for target in targets {
        let command: Vec<_> = ["emit", "target"].into_iter().chain(target).collect();
        let emitted = support::faun(&command, &package.entry(), &[], b"");
        assert_eq!(emitted.status, Some(0), "{command:?}: {}", emitted.stderr);
        for rule in RULES {
            assert!(
                !emitted.stdout.contains(&format!(" {rule} ")),
                "{command:?}"
            );
        }
    }
}
