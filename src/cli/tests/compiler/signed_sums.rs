//! Sums of signed numbers whose magnitudes fit a word, and of some that do not.

use crate::support::{MACHINES, Package, Ran, faun};

/// `near` adds numbers with a bound, `far` numbers without one. The sums at
/// the end lie on both sides of where a magnitude stops fitting a word.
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

/// Three words hold a `Moved`: which way, a `U8` and a `Nat`.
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

/// No `Marked` is ever built, so every `Int` fits a word though the one in its
/// arm would not.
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
