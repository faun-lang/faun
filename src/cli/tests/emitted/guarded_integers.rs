//! Tests that a guard on an integer bounds it on both sides of zero. The
//! compiler matches on the sign separately, so each sign gets its bound from
//! its own match.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, faun};

fn walking_under(guard: &str) -> String {
    format!(
        "
        weekdays : (Int, Nat, U64) -> U64
        weekdays(_, 0, sum) -> sum
        weekdays(day, left, sum) ->
          weekdays(day, left - 1, sum + U64.wrap(((day + Int.of_nat(left)) % 7).abs()))

        main!(host) -> (
          args = host.args!()
          given = args.get(1).try_map(Int.from_utf8).ok_or(0)
          {guard}
          sum = weekdays(day, 10, 0) + weekdays(day - 5, args.size(), 0)
          host.println!(\"${{day}} ${{sum}}\")
          host.exit!(0)
        )
        "
    )
}

const BOTH_SIDES: [&str; 4] = [
    "day = if given is -1000000..1000000 then given else 0",
    "day = if given >= -1000000 & given <= 1000000 then given else 0",
    "day = if given > 1000000 | given < -1000000 then 0 else given",
    "day = given.max(-1000000).min(1000000)",
];

#[test]
fn guard_on_both_sides_of_zero_bounds_an_integer() {
    for guard in BOTH_SIDES {
        let emitted = Emitted::of(Stage::Target, &walking_under(guard));
        let weekdays = emitted.function("weekdays");
        let calls = weekdays.count(Pattern::Call("nat.add"));
        assert_eq!(calls, 0, "{guard}: {weekdays:?}");
    }
}

#[test]
fn guard_on_one_side_of_zero_leaves_the_other_unbounded() {
    for guard in ["day = given.min(1000000)", "day = given.max(-1000000)"] {
        let emitted = Emitted::of(Stage::Target, &walking_under(guard));
        let weekdays = emitted.function("weekdays");
        let calls = weekdays.count(Pattern::Call("nat.add"));
        assert!(calls > 0, "{guard}: {weekdays:?}");
    }
}

#[test]
fn guarded_integers_are_what_they_were() {
    let far = "-100000000000000000000000000";
    for (guard, given, printed) in [
        (BOTH_SIDES[0], "-1000000", "-1000000 29"),
        (BOTH_SIDES[1], "1000001", "0 34"),
        (BOTH_SIDES[2], far, "0 34"),
        (BOTH_SIDES[3], far, "-1000000 29"),
        (
            "day = given.min(1000000)",
            far,
            "-100000000000000000000000000 31",
        ),
    ] {
        let package = Package::new("guarded-integers", &walking_under(guard));
        for target in MACHINES {
            let ran = faun(
                &["run", "--target", target],
                &package.entry(),
                &[given],
                b"",
            );
            assert!(
                ran.stdout.starts_with(printed),
                "{target}: {guard}: {}{}",
                ran.stdout,
                ran.stderr
            );
        }
    }
}
