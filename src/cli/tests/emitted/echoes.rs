use crate::support::emitted::{Emitted, Stage};
use crate::support::{Package, faun};
use faun_machine::ir::Class;

/// `walk` returns the lists and `z` as it was given them, through `step` and
/// through its own calls. It changes only `x` and `y`.
const WALK: &str = "
  Big = {a: List(Nat), b: List(Nat), c: List(Nat), x: Nat, y: Nat, z: Nat}

  step : (Big, Nat) -> Big
  step(big, n) -> if n % 3 == 0 then {x: big.x + n, *big} else {y: big.y + n, *big}

  walk : (Big, Nat) -> Big
  walk(big, 0) -> big
  walk(big, n) -> step(walk(step(big, n), n - 1), n)

  main!(host) -> (
    args = host.args!()
    start = {a: [1], b: List.range(args.size() + 2), c: [], x: args.size(), y: 0, z: 7}
    big = walk(start, 30 + args.size())
    host.println!(\"${big.x} ${big.y} ${big.a.size()} ${big.b.size()} ${big.c.size()} ${big.z}\")
    host.exit!(0)
  )
";

#[test]
fn a_caller_reads_what_a_call_hands_back_from_what_it_passed() {
    let emitted = Emitted::of(Stage::Claims, WALK);
    let walk = emitted.function("walk");
    let returns = walk.returns();
    assert!(
        !returns
            .iter()
            .any(|class| matches!(class, Class::Buffer(_))),
        "{returns:?}"
    );
    let package = Package::new("echoes-walk", WALK);
    let ran = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, "331 662 1 3 0 7\n");
}

#[test]
fn a_result_changed_on_any_path_is_still_answered() {
    let emitted = Emitted::of(Stage::Claims, WALK);
    let walk = emitted.function("walk");
    let returns = walk.returns();
    assert_eq!(
        returns
            .iter()
            .filter(|class| **class == Class::Natural)
            .count(),
        2,
        "x and y: {returns:?}"
    );
}
