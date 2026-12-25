//! Tests how signed numbers are carried. A signed number is a sign and a
//! natural.
//!
//! The compiler bounds each family of signed numbers by the values that are
//! built into it. So a family of small numbers is carried as one signed word,
//! even if another family in the same program grows without limit.
//!
//! A family stays a natural if it takes a number read from input or one grown
//! in a loop. All the numbers in one field of a recursive structure are in the
//! same family, so one such number makes all of them naturals.

use std::collections::BTreeSet;

use crate::support::{MACHINES, Package, Ran, faun};

/// The square of this needs 197 bits.
const READ: &str = "-123456789012345678901234567890";
const SQUARED: &str = "15241578753238836750495351562536198787501905199875019052099";

/// Returns a program whose `tally` starts with the lean `first`. After that,
/// the lean is always in -3..=3.
///
/// The program also squares a number read from input, so that it always
/// contains a family without a bound.
fn leaning(first: &str) -> String {
    format!(
        r"
tally : (Int, List(Nat), Nat) -> Nat
tally(_, [], sum) -> sum
tally(lean, [x, *rest], sum) -> (
  tilt = lean * 3 - Int.of_nat(x % 16)
  tally(Int.of_nat(x % 7) - 3, rest, sum + Nat.from_int(tilt.max(-5) + 5).ok_or(0))
)

main!(host) -> (
  args = host.args!()
  n = 40 + args.size()
  read = args.get(1).try_map(Int.from_utf8).ok_or(7)
  host.println!((read * read - 1).inspect())
  host.println!(tally({first}, List.range(n), 0).inspect())
  host.exit!(0)
)
"
    )
}

/// Returns a program with two chains of the same type. Every number in the
/// first is in -1..=5. The numbers in the second are scaled by `scale`.
fn chained(scale: &str) -> String {
    format!(
        r#"
Chain : [End, Link(Int, Chain)]

chain : (List(Nat), Int) -> Chain
chain([], _) -> End
chain([x, *rest], scale) -> Link(Int.of_nat(x % 4) * scale - 1, chain(rest, scale))

total : (Chain, Int) -> Int
total(End, sum) -> sum
total(Link(x, rest), sum) -> total(rest, sum + x)

widest : (Chain, Nat) -> Nat
widest(End, most) -> most
widest(Link(x, rest), most) -> widest(rest, most.max(Nat.from_int(x * x).ok_or(0)))

main!(host) -> (
  args = host.args!()
  n = 40 + args.size()
  read = args.get(1).try_map(Int.from_utf8).ok_or(5)
  host.println!((read * read - 1).inspect())
  small = chain(List.range(n), 2)
  large = chain(List.range(n), {scale})
  host.println!("${{widest(small, 0)}} ${{total(small, 0)}} ${{widest(large, 0)}} ${{total(large, 0)}}")
  host.exit!(0)
)
"#
    )
}

fn machine(package: &Package) -> String {
    let Ran {
        status,
        stdout,
        stderr,
    } = faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{stderr}");
    stdout
}

/// Returns the classes of the magnitudes that some loop carries after their
/// sign.
fn magnitudes(machine: &str) -> BTreeSet<&str> {
    let mut found = BTreeSet::new();
    let regions = machine.lines().map(str::trim_start);
    for line in regions.filter(|line| line.starts_with('r') && line.ends_with("):")) {
        let carried: Vec<&str> = line.trim_end_matches("):").split(", ").collect();
        for pair in carried.windows(2) {
            if pair[0].ends_with(": 0..1") {
                found.extend(pair[1].split_once(": ").map(|(_, class)| class));
            }
        }
    }
    found
}

/// Returns the class of the result of `widest`, which is the square of a number
/// read out of a chain.
fn widest(machine: &str) -> &str {
    let line = machine
        .lines()
        .find(|line| line.starts_with("fn ") && line.contains(" widest("))
        .unwrap_or_else(|| panic!("no widest in {machine}"));
    let (_, returned) = line.split_once(" -> ").expect("a result");
    returned.trim_end_matches(|c: char| c != ')')
}

fn prints(package: &Package, name: &str, alone: &str, read: &str) {
    for (args, expected) in [(&[][..], alone), (&[READ][..], read)] {
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), args, b"");
            assert_eq!(
                (status, stdout.as_str()),
                (Some(0), expected),
                "{name} {target} {args:?}: {stderr}"
            );
        }
    }
}

#[test]
fn a_small_signed_number_is_one_word_beside_a_large_one() {
    let package = Package::new("signed-small", &leaning("Int.of_nat(n % 5) - 2"));
    let machine = machine(&package);
    assert_eq!(magnitudes(&machine), BTreeSet::new(), "{machine}");
    prints(&package, "small", "48\n77\n", &format!("{SQUARED}\n82\n"));
}

#[test]
fn a_signed_number_read_from_input_has_no_bound() {
    let package = Package::new("signed-read", &leaning("read"));
    let machine = machine(&package);
    assert_eq!(magnitudes(&machine), ["natural"].into(), "{machine}");
    prints(&package, "read", "48\n101\n", &format!("{SQUARED}\n77\n"));
}

#[test]
fn a_signed_number_grown_in_a_loop_has_no_bound() {
    let grown = "List.range(n).fold(1, |sum, i| Int.of_nat(i) - sum * 3)";
    let package = Package::new("signed-grown", &leaning(grown));
    let machine = machine(&package);
    assert_eq!(magnitudes(&machine), ["natural"].into(), "{machine}");
    let read = format!("{SQUARED}\n348773027856695645092\n");
    prints(&package, "grown", "48\n75\n", &read);
}

#[test]
fn a_recursive_structure_has_one_bound_for_all_it_holds() {
    let package = Package::new("signed-chains", &chained("3"));
    assert_eq!(widest(&machine(&package)), "(0..64)");
    let read = format!("{SQUARED}\n25 80 64 141\n");
    prints(&package, "chains", "24\n25 79 64 139\n", &read);

    let package = Package::new("signed-chain-read", &chained("read"));
    assert_eq!(widest(&machine(&package)), "(natural)");
    let read = format!(
        "{SQUARED}\n25 80 137174208779149530754458164063566529821591220872282578876241 \
         -7530864129753086412975308641332\n"
    );
    prints(&package, "chain read", "24\n25 79 196 259\n", &read);
}
