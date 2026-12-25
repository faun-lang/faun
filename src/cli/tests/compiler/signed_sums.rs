//! Sums of signed numbers whose magnitudes fit a word, and of some that do not.

use crate::support::{MACHINES, Package, Ran, faun, runs_with_baseline};

/// `near` adds numbers that have a bound, and `far` adds numbers without one.
/// The sums at the end are on both sides of the largest magnitude that fits a
/// word.
const SUMS: &str = r#"
near : (List(Nat), Nat) -> Nat
near([], sum) -> sum
near([x, *rest], sum) -> (
  a = Int.of_nat(x % 16) - 8
  b = Int.of_nat(x % 7) - 3
  near(rest, sum + Nat.from_int(a - b + 300).ok_or(0))
)

far : (List(Nat), Int, Int) -> Int
far([], sum, _) -> sum
far([x, *rest], sum, scale) -> far(rest, sum + (Int.of_nat(x) - 20) * scale, scale)

main!(host) -> (
  args = host.args!()
  numbers = List.range(40 + args.size())
  read = args.get(1).try_map(Int.from_utf8).ok_or(-3)
  host.println!("${near(numbers, 0)} ${far(numbers, read, read)}")
  edges = [0, 4611686018427387903, -4611686018427387904, 9223372036854775807, -9223372036854775808]
  sums = edges.flat_map(|x| edges.map(|y| x + y + read - read))
  host.println!(sums.fold("", |text, sum| "${text}${sum} "))
  host.exit!(0)
)
"#;

#[test]
fn sums_agree_on_both_sides_of_a_word() {
    let package = Package::new("signed-sums", SUMS);
    let edges = [
        0,
        4_611_686_018_427_387_903_i128,
        -4_611_686_018_427_387_904,
        9_223_372_036_854_775_807,
        -9_223_372_036_854_775_808,
    ];
    let sums: String = edges
        .iter()
        .flat_map(|x| edges.map(|y| format!("{} ", x + y)))
        .collect();
    for (read, numbers) in [
        (None, 40),
        (Some(-5_000_000_000_000_000_000_i128), 41),
        (Some(4_611_686_018_427_387_904), 41),
    ] {
        let scale = read.unwrap_or(-3);
        // The program's own name is an argument too.
        let numbers = numbers + 1;
        let near: i128 = (0..numbers).map(|x| (x % 16 - 8) - (x % 7 - 3) + 300).sum();
        let far: i128 = scale + (0..numbers).map(|x| (x - 20) * scale).sum::<i128>();
        let args: Vec<String> = read.iter().map(ToString::to_string).collect();
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), &args, b"");
            assert_eq!(
                (status, stdout),
                (Some(0), format!("{near} {far}\n{sums}\n")),
                "{target} {read:?}: {stderr}"
            );
        }
    }
}

/// Integer parts of floats, their total, and how far each is from a number.
const ROUNDED: &str = r#"
main!(host) -> (
  args = host.args!().drop(1)
  floats = args.map(|text| F64.from_utf8(text).ok_or(0.25))
  (total, apart, odd) = floats.with_index().fold((0, 0, 0), |(total, apart, odd), (k, x)| (
    whole = x.integer_part().ok_or(0)
    (total + whole, apart + (whole - Int.of_nat(k)).abs(), odd + whole % 2)
  ))
  host.println!("${total} ${apart} ${odd}")
  host.exit!(0)
)
"#;

/// A `Moved` is stored in three words: one for which constructor it is, one for
/// the `U8` and one for the `Nat`.
const MOVED: &str = r#"
Moved : [Up(U8), Down(Nat)].(
  to_int : Moved -> Int
  to_int(Up(by)) -> Int.of_nat(by.to_nat())
  to_int(Down(by)) -> -1 - Int.of_nat(by)
)

moved : Nat -> Moved
moved(x) -> if x % 2 == 0 then Up(U8.wrap(x)) else Down(x * 1000000000000000000)

main!(host) -> (
  total = List.range(host.args!().size() + 40).fold(0, |total, x| total + moved(x).to_int())
  host.println!("${total}")
  host.exit!(0)
)
"#;

#[test]
fn a_sum_reads_a_type_whose_arms_hold_different_numbers() {
    let package = Package::new("signed-sums-moved", MOVED);
    let total: i128 = (0..41_i128)
        .map(|x| match x % 2 {
            0 => x,
            _ => -1 - x * 1_000_000_000_000_000_000,
        })
        .sum();
    for target in MACHINES {
        let Ran { stdout, stderr, .. } =
            faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(stdout, format!("{total}\n"), "{target}: {stderr}");
    }
}

/// The program never builds a `Marked`. So every `Int` that it does build fits
/// a word, although the one in the `Marked` arm wouldn't.
const UNBUILT: &str = r#"
Chain : [End(U64), Marked(U16, Nat), Link(Int, Chain)].(
  inspect : Chain -> Str
)

main!(host) -> (
  short = List.range(host.args!().size()).fold(End(U64.wrap(0)), |_, _| Link(0, End(U64.wrap(0))))
  long = Link(-1, short)
  host.println!("${long}")
  shown = (short is (
    End(_) then {by: Int.of_nat(0), mark: 0}
    Marked(65535, _) then {by: Int.of_nat(0), mark: 0}
    Marked(_, mark) then {by: Int.of_nat(18446744073709551617), mark: mark}
    Link(by, _) then {by: by, mark: 0}
  ))
  host.println!("${shown}")
  host.exit!(0)
)
"#;

#[test]
fn an_arm_that_never_runs_can_hold_a_number_past_a_word() {
    let package = Package::new("signed-sums-unbuilt", UNBUILT);
    for target in MACHINES {
        let Ran { stdout, stderr, .. } =
            faun(&["run", "--target", target], &package.entry(), &[], b"");
        let expected = "Link(-1, Link(0, End(0)))\n{by: 0, mark: 0}\n";
        assert_eq!(stdout, expected, "{target}: {stderr}");
    }
}

/// The largest floats and integers here are too large for a sum that is held in
/// one word. The total grows past that size and comes back.
#[test]
fn integer_parts_of_floats_add_up_exactly() {
    let package = Package::new("signed-sums-rounded", ROUNDED);
    let limit = 2.0_f64.powi(58);
    let lists: [&[f64]; 6] = [
        &[0.5, -0.5, -0.0, 1.5, -1.5, 40.0, -40.75],
        &[f64::NAN, f64::INFINITY, -7.5, f64::NEG_INFINITY, 3.0],
        &[limit - 256.0, 1.0, limit, -limit, -limit - 256.0, -1.0],
        &[
            2.0_f64.powi(62),
            -(2.0_f64.powi(62)),
            2.0_f64.powi(63),
            -1.0,
        ],
        &[1e30, 2.5, -1e30, -2.5, -1e30, 9.0],
        &[f64::MIN_POSITIVE, -f64::MIN_POSITIVE, 0.999, -0.999],
    ];
    for floats in lists {
        let mut totals = [0_i128; 3];
        for (k, float) in (0..).zip(floats) {
            let whole = if float.is_finite() { exact(*float) } else { 0 };
            totals[0] += whole;
            totals[1] += (whole - k).abs();
            totals[2] += whole.rem_euclid(2);
        }
        let expected = format!("{} {} {}\n", totals[0], totals[1], totals[2]);
        let args: Vec<String> = (floats.iter())
            .map(|float| match float {
                float if float.is_nan() => "NaN".into(),
                float if float.is_infinite() => {
                    format!("{}Infinity", if *float < 0.0 { "-" } else { "" })
                }
                float => format!("{float:e}"),
            })
            .collect();
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        // The code that reads floats is too large for the 6502.
        for run in runs_with_baseline(&["x86_64-linux", "wasm32-wasi"]) {
            let Ran { stdout, stderr, .. } = faun(&run, &package.entry(), &args, b"");
            assert_eq!(stdout, expected, "{run:?} {args:?}: {stderr}");
        }
    }
}

#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "every float here has an integer part of fewer than 128 bits"
)]
const fn exact(float: f64) -> i128 {
    float as i128
}
