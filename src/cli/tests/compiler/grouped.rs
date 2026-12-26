//! A group's list can disappear only when every reader agrees on what to keep.

use crate::support::{Package, faun};

fn check(consumer: &str, field: &str, expected: &str) {
    let source = format!(
        r"
main!(host) -> (
  n = host.args!().get(1).try_map(Nat.from_utf8).ok_or(0)
  sales = List.range(n).map(|i| {{key: (i + 2) % 3, price: i * 7 + 1}})
  groups = Map.grouped(sales, .key).to_list()
  result = groups.{consumer}
  host.println!(result.inspect())
  host.exit!(0)
)
"
    );
    let package = Package::new("grouped-sales", &source);
    let entry = package.entry();
    for target in ["x86_64-linux", "aarch64-macos"] {
        let command = ["emit", "barb", "--after=grouped", "--target", target];
        let ir = faun(&command, &entry, &[], b"");
        assert_eq!(ir.status, Some(0), "{}", ir.stderr);
        assert!(ir.stdout.contains(field), "{target} {consumer}");
    }
    for (n, answer) in [("0", "[]"), ("7", expected)] {
        let run = faun(&["run", "--target=x86_64-linux"], &entry, &[n], b"");
        assert_eq!(run.status, Some(0), "{}", run.stderr);
        assert_eq!(run.stdout.trim_end(), answer, "{consumer} {n}");
    }
}

#[test]
fn sums_a_field_in_order_of_first_key() {
    check(
        "map(|(key, rows)| (key, rows.map(.price).sum()))",
        "= Filled(Nat, Nat)",
        "[(2, 66), (0, 37), (1, 51)]",
    );
}

#[test]
fn counts_even_when_pairs_pass_through_a_sort() {
    check(
        "sort_on(|(key, _)| key).map(|(key, rows)| (key, rows.size()))",
        "= Filled(Nat, Nat)",
        "[(0, 2), (1, 2), (2, 3)]",
    );
}

#[test]
fn keeps_groups_when_two_readers_disagree() {
    check(
        "map(|(key, rows)| (key, rows.map(.price).sum() + rows.size()))",
        "= Filled(Nat, List<",
        "[(2, 69), (0, 39), (1, 53)]",
    );
}

#[test]
fn keeps_groups_when_a_member_is_observed() {
    check(
        "map(|(key, rows)| (key, rows.size() + rows.map(.price).get(0).ok_or(0)))",
        "= Filled(Nat, List<",
        "[(2, 4), (0, 10), (1, 17)]",
    );
}
