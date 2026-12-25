use std::cmp::Ordering;
use std::fmt::Write as _;

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{Package, faun, run_file};
use faun_machine::ir::Binary;

const BELOW_ZERO: &str = "
    main!(host) -> (
      args = host.args!()
      n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
      x = F32.of_bits(U32.wrap(n))
      host.exit!(if x.compare(0.0) == Lt then 13 else 17)
    )
";

/// A comparison with zero and one between two floats, for a target that has no
/// float comparisons.
const PATTERNS_ONLY: &str = "
    main!(host) -> (
      x = F32.of_bits(host.bus.read32!(0))
      y = F32.of_bits(host.bus.read32!(4))
      host.exit!(if x.compare(0.0) == Lt then 13 if x.compare(y) == Lt then 15 else 17)
    )
";

#[test]
fn float_order_below_positive_zero_tests_one_interval() {
    use faun_machine::ir::Relation::FloatNotAbove;

    let emitted = Emitted::of_target(Stage::Target, "armv6m-mkr1010", PATTERNS_ONLY);
    let main = emitted.function("main!");
    // One for the threshold, and one for each pattern in the other order.
    assert_eq!(main.count(Pattern::Uses(2_139_095_041)), 4, "{main:?}");
    assert_eq!(main.count(Pattern::Uses(2_143_289_344)), 0, "{main:?}");
    assert_eq!(
        main.count(Pattern::Compare(FloatNotAbove(
            barb::float::Format::Binary32
        ))),
        0,
        "{main:?}"
    );
}

/// Even a target that compares floats tests for a negative number as one
/// interval of bit patterns.
///
/// A float comparison would settle the answer only for a positive value. It
/// would also occupy the adder that a loop of sums is waiting for.
#[test]
fn float_order_below_positive_zero_tests_one_interval_where_floats_compare() {
    use barb::float::Format::Binary32;
    use faun_machine::ir::Relation::FloatNotAbove;

    for target in ["x86_64-linux", "aarch64-macos", "wasm32-wasi"] {
        let emitted = Emitted::of_target(Stage::Target, target, BELOW_ZERO);
        let main = emitted.function("main!");
        assert_eq!(
            main.count(Pattern::Compare(FloatNotAbove(Binary32))),
            0,
            "{target}: {main:?}"
        );
        assert_eq!(
            main.count(Pattern::Uses(2_139_095_041)),
            1,
            "{target}: {main:?}"
        );
    }
}

#[test]
fn float_order_below_positive_zero_holds_for_negative_zero_alone_of_the_zeros_and_nans() {
    let package = Package::new("below-zero", BELOW_ZERO);
    for (bits, expected) in [
        (0_u32, 17),
        (0x8000_0000, 13),
        (1, 17),
        (0x8000_0001, 13),
        (0x7f80_0000, 17),
        (0xff80_0000, 13),
        (0x7fc0_0000, 17),
        (0xffc0_0000, 17),
        (0xff80_0001, 17),
    ] {
        for target in ["x86_64-linux", "wasm32-wasi"] {
            let ran = faun(
                &["run", "--target", target],
                &package.entry(),
                &[&bits.to_string()],
                b"",
            );
            assert_eq!(
                ran.status,
                Some(expected),
                "{target} {bits:x}: {}",
                ran.stderr
            );
        }
    }
}

#[test]
fn positive_threshold_follows_the_total_order() {
    let source = BELOW_ZERO.replace("x.compare(0.0) == Lt", "(x * x).compare(0.0) == Gt");
    let package = Package::new("positive-threshold", &source);
    for (bits, expected) in [
        (0_u32, 17),
        (0x8000_0000, 17),
        (0x3f80_0000, 13),
        (0x8000_0001, 17),
        (0x7f80_0000, 13),
        (0xff80_0000, 13),
        (0x7fc0_0000, 13),
        (0xffc0_0000, 13),
    ] {
        let ran = faun(&["run"], &package.entry(), &[&bits.to_string()], b"");
        assert_eq!(ran.status, Some(expected), "{bits:x}: {}", ran.stderr);
    }
}

#[test]
fn unordered_float_comparison_does_not_use_the_total_order_interval() {
    let source = BELOW_ZERO.replace("x.compare(0.0) == Lt", "x.partial_compare(0.0) == Ok(Lt)");
    let emitted = Emitted::of(Stage::Target, &source);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::Uses(2_139_095_041)), 0, "{main:?}");
    let package = Package::new("partial-float-order", &source);
    let ran = faun(&["run"], &package.entry(), &["2147483648"], b"");
    assert_eq!(ran.status, Some(17), "{}", ran.stderr);
}

fn variable_less() -> String {
    BELOW_ZERO.replace(
        "host.exit!(if x.compare(0.0)",
        "m = Nat.from_utf8(args.get(2).ok_or([])).ok_or(0)
      y = F32.of_bits(U32.wrap(m))
      host.exit!(if x.compare(y)",
    )
}

#[test]
fn variable_float_less_compares_nonnegative_patterns_without_constructing_ranks() {
    let source = variable_less();
    for target in ["x86_64-linux", "aarch64-macos", "wasm32-wasi"] {
        let emitted = Emitted::of_target(Stage::Target, target, &source);
        let main = emitted.function("main!");
        assert!(
            main.count(Pattern::Bounded(Binary::Or, u64::from(u32::MAX))) > 0,
            "{target}: {main:?}"
        );
        assert_eq!(
            main.count(Pattern::Uses(2_143_289_344)),
            0,
            "{target}: {main:?}"
        );
    }
}

#[test]
fn variable_float_less_reads_patterns_only_where_the_floats_are_not_ordered_and_unequal() {
    use barb::float::Format::Binary32;
    use faun_machine::ir::Relation::FloatNotAbove;

    let source = variable_less();
    for target in ["x86_64-linux", "aarch64-macos", "wasm32-wasi"] {
        let emitted = Emitted::of_target(Stage::Target, target, &source);
        let main = emitted.function("main!");
        // The floats are compared for "not above" and then "not below". The bit
        // patterns come after that.
        assert_eq!(
            main.count(Pattern::Compare(FloatNotAbove(Binary32))),
            2,
            "{target}: {main:?}"
        );
    }
}

struct Format {
    bits: u16,
    one: u64,
    infinity: u64,
    quiet: u64,
}

impl Format {
    const fn sign(&self) -> u64 {
        1 << (self.bits - 1)
    }

    fn patterns(&self) -> Vec<u64> {
        [
            0,
            1,
            self.one - 1,
            self.one,
            self.one + 1,
            self.infinity - 1,
            self.infinity,
            self.infinity + 1,
            self.quiet,
        ]
        .into_iter()
        .flat_map(|raw| [raw, raw | self.sign()])
        .collect()
    }

    const fn rank(&self, raw: u64) -> u64 {
        let magnitude = raw & (self.sign() - 1);
        if magnitude > self.infinity {
            u64::MAX
        } else if raw != magnitude {
            self.sign() - 1 - magnitude
        } else {
            self.sign() + magnitude
        }
    }
}

fn comparisons(left: &str, right: &str) -> String {
    [
        format!("({left} < {right}).to_nat()"),
        format!("({left} <= {right}).to_nat()"),
        format!("({left} == {right}).to_nat()"),
        format!("({left} != {right}).to_nat()"),
        format!("({left} > {right}).to_nat()"),
        format!("({left} >= {right}).to_nat()"),
        format!("({left}.compare({right}) == Lt).to_nat()"),
        format!("({left}.compare({right}) == Eq).to_nat()"),
        format!("({left}.compare({right}) == Gt).to_nat()"),
    ]
    .join(", ")
}

fn program(format: &Format) -> String {
    let bits = format.bits;
    let patterns = format.patterns();
    let test = comparisons("x", "y");
    let mut source = format!(
        "\n    dynamic : (F{bits}, F{bits}) -> List(Nat)
    dynamic(x, y) -> [{test}]
    constant : (F{bits}) -> List(Nat)
    constant(x) -> ["
    );
    for index in [0, 1, 6, 7, 12, 13, 16, 17] {
        let threshold = format!("F{bits}.of_bits({})", patterns[index]);
        write!(
            source,
            "{}, {}, ",
            comparisons("x", &threshold),
            comparisons(&threshold, "x")
        )
        .unwrap();
    }
    writeln!(
        source,
        "]
    app : {{stdin: List(U8), *}} -> Str
    app(input) -> (
      patterns = {patterns:?}
      values = input.stdin.map(|i| F{bits}.of_bits(U{bits}.wrap(patterns.get(i.to_nat()).ok_or(0))))
      fixed = values.flat_map(constant)
      varying = values.flat_map(|x| values.flat_map(|y| dynamic(x, y)))
      fixed.concat(varying).map(.inspect()).join(\"\")
    )
    main!(host) -> host.run_stdin!(app)"
    )
    .unwrap();
    source
}

fn append_expected(result: &mut String, order: Ordering) {
    for yes in [
        order.is_lt(),
        order.is_le(),
        order.is_eq(),
        order.is_ne(),
        order.is_gt(),
        order.is_ge(),
        order.is_lt(),
        order.is_eq(),
        order.is_gt(),
    ] {
        result.push(if yes { '1' } else { '0' });
    }
}

fn expected(format: &Format) -> String {
    let patterns = format.patterns();
    let mut result = String::new();
    for &left in &patterns {
        for index in [0, 1, 6, 7, 12, 13, 16, 17] {
            let order = format.rank(left).cmp(&format.rank(patterns[index]));
            append_expected(&mut result, order);
            append_expected(&mut result, order.reverse());
        }
    }
    for &left in &patterns {
        for &right in &patterns {
            append_expected(&mut result, format.rank(left).cmp(&format.rank(right)));
        }
    }
    result.push('\n');
    result
}

#[test]
fn float_order_agrees_with_the_interpreter_on_boundary_patterns() {
    for format in [
        Format {
            bits: 32,
            one: 0x3f80_0000,
            infinity: 0x7f80_0000,
            quiet: 0x7fc0_0000,
        },
        Format {
            bits: 64,
            one: 0x3ff0_0000_0000_0000,
            infinity: 0x7ff0_0000_0000_0000,
            quiet: 0x7ff8_0000_0000_0000,
        },
    ] {
        let package = Package::new("float-order", &program(&format));
        let input: Vec<_> = (0..u8::try_from(format.patterns().len()).unwrap()).collect();
        let reference = run_file(&package.entry(), &input);
        assert_eq!(reference.status, 0);
        assert_eq!(reference.written, expected(&format));
        for target in ["x86_64-linux", "wasm32-wasi"] {
            let ran = faun(&["run", "--target", target], &package.entry(), &[], &input);
            assert_eq!(ran.status, Some(0), "{target}: {}", ran.stderr);
            assert_eq!(ran.stdout, reference.written, "{target}");
        }
    }
}

#[test]
fn compares_bounded_float_elements_directly_unless_the_divisor_can_be_zero() {
    for (divisor, guarded, expected) in [("32.0", false, 13), ("x", true, 17)] {
        let source = format!(
            "
            main!(host) -> (
              args = host.args!()
              xs = List.range(args.size() + 3).map(|i| (
                x = F32.round_of_nat(i % 32)
                x / {divisor}
              ))
              a = xs.get(0).ok_or(0.0)
              b = xs.get(1).ok_or(0.0)
              host.exit!(if a.compare(b) == Lt then 13 else 17)
            )
            "
        );
        for target in ["x86_64-linux", "aarch64-macos", "wasm32-wasi"] {
            let emitted = Emitted::of_target(Stage::Target, target, &source);
            let main = emitted.function("main!");
            assert_eq!(
                main.count(Pattern::Uses(2_139_095_041)) > 0,
                guarded,
                "{target}: {main:?}"
            );
        }
        let package = Package::new("element-order", &source);
        let ran = faun(&["run"], &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(expected), "{}", ran.stderr);
    }
}

const CLAMPS: &str = "
    main!(host) -> (
      args = host.args!()
      n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
      x = F32.of_bits(U32.wrap(n))
      a = x.max(0.0).min(255.0)
      b = (x + 1.0).max(0.0).min(255.0)
      c = (x - 1.0).max(0.0).min(255.0)
      d = x.max(-0.0).min(255.0)
      bits = [a, b, c, d].map(|v| v.to_bits().to_nat())
      _ = host.stdout.write!(bits.inspect().to_utf8())
      host.exit!(0)
    )";

#[test]
fn shared_float_clamps_read_patterns_only_where_one_test_decides() {
    use barb::float::Format::{Binary32, Binary64};
    use faun_machine::ir::Relation::FloatNotAbove;

    let wide = CLAMPS.replace("F32", "F64").replace("U32", "U64");
    for (source, format, upper, negative) in [
        (
            CLAMPS,
            Binary32,
            255.0_f32.to_bits().into(),
            f32::INFINITY.to_bits().into(),
        ),
        (
            wide.as_str(),
            Binary64,
            255.0_f64.to_bits(),
            f64::INFINITY.to_bits(),
        ),
    ] {
        let emitted = Emitted::of(Stage::Target, source);
        let main = emitted.function("main!");
        // Each clamp has an upper and a lower bound. For three of the upper
        // bounds, the lower bound has proved that the pattern is nonnegative or
        // NaN, so the pattern is compared: as a word where `x` is one, and as a
        // float where it is a sum. The fourth may read `-0.0`, whose pattern is
        // above every positive one, so it compares floats.
        //
        // The three lower bounds at `0.0` ask whether the float is above it,
        // which is one float comparison each. The one at `-0.0` asks whether
        // the float is below `0.0`, which is the interval of negative patterns.
        assert_eq!(main.count(Pattern::Uses(upper + 1)), 4, "{main:?}");
        assert_eq!(main.count(Pattern::Uses(negative + 1)), 1, "{main:?}");
        let floats = Pattern::Compare(FloatNotAbove(format));
        assert_eq!(main.count(floats), 3 + 3, "{main:?}");
    }
}

#[test]
fn shared_clamps_preserve_zero_sign_and_sort_nan_last() {
    let package = Package::new("shared-clamp", CLAMPS);
    let high = 255.0_f32.to_bits();
    let one = 1.0_f32.to_bits();
    let minus_zero = 1_u32 << 31;
    for (bits, expected) in [
        (0, [0, one, 0, 0]),
        (1, [1, one, 0, 1]),
        (minus_zero, [0, one, 0, minus_zero]),
        (minus_zero + 1, [0, one, 0, minus_zero]),
        (high, [high, high, 254.0_f32.to_bits(), high]),
        (0x7f80_0000, [high; 4]),
        (0xff80_0000, [0, 0, 0, minus_zero]),
        (0x7f80_0001, [high; 4]),
        (0xffc0_0001, [high; 4]),
    ] {
        let ran = faun(&["run"], &package.entry(), &[&bits.to_string()], b"");
        assert_eq!(ran.status, Some(0), "{bits:x}: {}", ran.stderr);
        assert_eq!(ran.stdout, format!("{expected:?}"), "{bits:x}");
    }
}

/// Clamps a float and turns it into an integer. The upper bound here fits a
/// byte. A test replaces it with one far past a word.
const CLAMPED_INTEGERS: &str = r#"
main!(host) -> (
  args = host.args!()
  x = F64.of_bits(U64.wrap(Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)))
  byte = x.max(0.0).min(255.0).integer_part().ok_or(0)
  host.println!("${U8.wrap(byte)}")
  host.exit!(0)
)
"#;

/// The clamp of [`CLAMPED_INTEGERS`] in a loop, of floats read as words.
const SUMMED_INTEGERS: &str = r"
main!(host) -> (
  args = host.args!()
  sum = args.fold(U64.zero, |sum, arg| (
    x = F64.of_bits(sum * 31 + U64.wrap(arg.size()))
    sum + U64.wrap(U8.wrap(x.max(0.0).min(255.0).integer_part().ok_or(0)))
  ))
  host.exit!(U8.wrap(sum))
)
";

/// Floats are clamped as bit patterns, before the compiler chooses how to store
/// naturals.
///
/// So an integer that is clamped within a word is known to be a plain number,
/// and no code tests whether it is an object. An integer that can be larger
/// than a word may be an object.
#[test]
fn an_integer_clamped_within_a_word_is_never_an_object() {
    let large = SUMMED_INTEGERS.replace("255.0", "1.0e30");
    for (source, objects) in [(SUMMED_INTEGERS, false), (large.as_str(), true)] {
        let emitted = Emitted::of(Stage::Target, source);
        let main = emitted.function("main!");
        let asked = main.count(Pattern::Call("nat.to_word"));
        assert_eq!(asked > 0, objects, "{main:?}");
    }
}

#[test]
fn clamped_integers_print_alike_whatever_the_float() {
    let large = CLAMPED_INTEGERS.replace("255.0", "1.0e30");
    let within = Package::new("clamped-integer", CLAMPED_INTEGERS);
    let past = Package::new("clamped-large-integer", &large);
    for (value, byte, wide) in [
        (0.0_f64, "0", "0"),
        (-0.0, "0", "0"),
        (-3.5, "0", "0"),
        (0.999, "0", "0"),
        (254.99, "254", "254"),
        (255.0, "255", "255"),
        (256.0, "255", "0"),
        (513.5, "255", "1"),
        (18_446_744_073_709_551_616.0, "255", "0"),
        (f64::INFINITY, "255", "0"),
        (f64::NEG_INFINITY, "0", "0"),
        (f64::NAN, "255", "0"),
        (-f64::NAN, "255", "0"),
    ] {
        let bits = value.to_bits().to_string();
        for (package, expected) in [(&within, byte), (&past, wide)] {
            let ran = faun(&["run"], &package.entry(), &[&bits], b"");
            assert_eq!(
                (ran.status, ran.stdout.trim()),
                (Some(0), expected),
                "{value}: {}",
                ran.stderr
            );
        }
    }
}
