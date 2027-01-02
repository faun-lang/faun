//! Tests that two functions that call each other in tail position become loops
//! in one machine function, even if each calls the other from several places.

use crate::support::{MACHINES, Package, faun};

const SOURCE: &str = r#"
main!(host) -> (
  n = host.args!().size() + 40
  host.println!("${up(n, 3, [])}")
  host.exit!(0)
)

# Each calls the other and itself from several places.
up : (Nat, Nat, List(Nat)) -> List(Nat)
up(0, _, seen) -> seen
up(left, step, seen) if left % 3 == 0 then down(left - 1, seen.append(step), step + 2)
up(left, step, seen) if left % 7 == 1 then down(left - 1, seen, step)
up(left, step, seen) -> up(left - 1, step + 1, seen)

down : (Nat, List(Nat), Nat) -> List(Nat)
down(0, seen, step) -> seen.append(step)
down(left, seen, step) if left % 5 == 0 then up(left - 1, step * 2, seen.append(left))
down(left, seen, step) if left % 4 == 2 then up(left - 1, step % 9, seen)
down(left, seen, step) -> down(left - 1, seen, step + 1)
"#;

#[test]
fn functions_that_take_turns_become_one() {
    let package = Package::new("turns", SOURCE);
    for target in MACHINES {
        let ran = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (ran.status, ran.stdout.trim()),
            (
                Some(0),
                "[5, 8, 35, 21, 30, 8, 2, 20, 9, 15, 28, 10, 62, 5, 7]"
            ),
            "{target}: {}",
            ran.stderr
        );
        let machine = faun(
            &["emit", "--target", target, "machine"],
            &package.entry(),
            &[],
            b"",
        );
        let declared = |name: &str| {
            machine
                .stdout
                .lines()
                .any(|line| line.starts_with("fn ") && line.contains(&format!(" {name}(")))
        };
        assert_eq!(
            (declared("up"), declared("down")),
            (true, false),
            "{target}"
        );
    }
}
