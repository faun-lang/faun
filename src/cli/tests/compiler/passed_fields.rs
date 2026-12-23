//! A record rebuilt in every arm of a match with a field passed through
//! unchanged is read, after the match, as that field: work on it before the
//! match and after it is seen to be the same work, as an order book's
//! cancel looks an identifier up and then removes it from the same map.

use crate::support::emitted::{Emitted, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// `kept` passes `items` through both arms; `changed` appends to it in one.
fn tally(rebuilt: &str) -> String {
    format!(
        r#"
Tally = {{items: List(Nat), count: Nat}}

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> if n == 7 then sum else total(rest, sum + n * n)

bumped : (Tally, Nat) -> Tally
bumped(tally, by) -> if by > 2 then {{count: tally.count + by, *tally}} else {rebuilt}

main!(host) -> (
  args = host.args!()
  items = List.range(args.size() + 5)
  tally = {{items, count: 1}}
  before = total(tally.items, 0)
  after = bumped(tally, args.size() + before % 3)
  host.println!("${{before}} ${{total(after.items, 0)}} ${{after.count}}")
  host.exit!(0)
)
"#
    )
}

fn kept() -> String {
    tally("{count: 0, *tally}")
}

fn changed() -> String {
    tally("{items: tally.items.append(1), count: 0}")
}

#[test]
fn reads_a_passed_field_as_what_was_passed() {
    let emitted = Emitted::of(Stage::Claims, &kept());
    assert!(emitted.calls("total") < 2);
}

#[test]
fn keeps_a_field_one_arm_changes() {
    let emitted = Emitted::of(Stage::Claims, &changed());
    assert_eq!(emitted.calls("total"), 2);
}

#[test]
fn passed_fields_print_alike_on_every_target() {
    for (source, name, alone) in [
        (kept(), "kept", "55 55 0"),
        (changed(), "changed", "55 56 0"),
    ] {
        let package = Package::new(name, &source);
        for (args, expected) in [(&[][..], alone), (&["a", "b"][..], "91 91 5")] {
            for target in MACHINES {
                let Ran {
                    status,
                    stdout,
                    stderr,
                } = faun(&["run", "--target", target], &package.entry(), args, b"");
                assert_eq!(
                    (status, stdout.trim()),
                    (Some(0), expected),
                    "{name} {target} {args:?}: {stderr}"
                );
            }
        }
    }
}
