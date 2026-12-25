//! Tests constant values of a recursive type whose step has two or more fields
//! besides the rest, such as `Step(Nat, Nat, Steps)`. Such a value is a chain
//! of cells.
//!
//! With only one other field it would be a buffer.
//!
//! The programs use a value alone, in a list long enough to grow, read back
//! from the list, as the default for a missing element, rebuilt, and dropped.
//! Every machine must run them.

use crate::support::{MACHINES, Package, Ran, faun};

const SOURCE: &str = r#"
        import faun {Succ}

        Steps : [End, Step(Nat, Nat, Steps)]

        Held : [Free, Held(List(Nat), Nat, List(Nat), Held)]

        total : Steps -> Nat
        total(End) -> 0
        total(Step(a, b, rest)) -> a + b + total(rest)

        sum : List(Nat) -> Nat
        sum(list) -> list.fold(0, |sum, each| sum + each)

        weight : Held -> Nat
        weight(Free) -> 0
        weight(Held(front, at, back, rest)) -> sum(front) * at + back.size() + weight(rest)

        bumped : Steps -> Steps
        bumped(End) -> End
        bumped(Step(a, b, rest)) -> Step(a + 1, b, bumped(rest))

        step : (Nat, Nat) -> Steps
        step(at, n) if at % 3 == 0 then End
        step(at, n) if at % 3 == 1 then Step(1, 2, Step(3, 4, End))
        step(at, n) -> Step(at, n, Step(n, 2, End))

        grown : (Nat, Nat, List(Steps)) -> List(Steps)
        grown(0, _, built) -> built
        grown(Succ(left), n, built) -> grown(left, n, built.append(step(left, n)))

        held : (Nat, Nat) -> Held
        held(at, n) if at % 2 == 0 then Free
        held(at, n) -> Held([at, n], 2, [1, 2, 3], Held([], 1, [n], Free))

        round : (Nat, Nat) -> Nat
        round(n, turn) -> (
          empties = List.repeat(End, n + 6).fold(0, |count, each| count + 1 + total(each))
          known = List.repeat(Step(1, 2, Step(3, 4, End)), n + 6).map(bumped).fold(0, |sum, each| sum + total(each))
          list = grown(40 + turn % 2, n, [])
          spare = Step(5, 6, End)
          read = total(list.get(7).ok_or(spare)) * 100 + total(list.get(99).ok_or(spare)) * 10 + total(list.get(99).ok_or(End))
          all = list.map(bumped).fold(0, |sum, each| sum + total(each))
          kept = list.drop(30).fold(0, |sum, each| sum + total(each))
          heavy = List.range(n + 20).map(|at| held(at, n)).fold(0, |sum, each| sum + weight(each))
          empties + known + read + all + kept + heavy
        )

        rounds : (Nat, Nat, Nat) -> Nat
        rounds(0, _, sum) -> sum
        rounds(Succ(left), n, sum) -> rounds(left, n, (sum + round(n, left)) % 1000003)

        main!(host) -> (
          args = host.args!()
          n = args.size()
          host.println!("${round(n, 0)} ${rounds(50, n, 0)}")
          host.exit!(0)
        )
        "#;

type Steps = Vec<(u64, u64)>;

fn step(at: u64, n: u64) -> Steps {
    match at % 3 {
        0 => vec![],
        1 => vec![(1, 2), (3, 4)],
        _ => vec![(at, n), (n, 2)],
    }
}

fn total(steps: &[(u64, u64)]) -> u64 {
    steps.iter().map(|(a, b)| a + b).sum()
}

fn bumped(steps: &[(u64, u64)]) -> Steps {
    steps.iter().map(|&(a, b)| (a + 1, b)).collect()
}

const fn weight(at: u64, n: u64) -> u64 {
    if at.is_multiple_of(2) {
        0
    } else {
        (at + n) * 2 + 3 + 1
    }
}

fn round(n: u64, turn: u64) -> u64 {
    let empties = n + 6;
    let known = (n + 6) * total(&bumped(&[(1, 2), (3, 4)]));
    let list: Vec<Steps> = (0..40 + turn % 2).rev().map(|at| step(at, n)).collect();
    let spare = vec![(5, 6)];
    let read = total(&list[7]) * 100 + total(list.get(99).unwrap_or(&spare)) * 10;
    let all: u64 = list.iter().map(|each| total(&bumped(each))).sum();
    let kept: u64 = list[30..].iter().map(|each| total(each)).sum();
    let heavy: u64 = (0..n + 20).map(|at| weight(at, n)).sum();
    empties + known + read + all + kept + heavy
}

#[test]
fn known_spines_of_wide_steps_run_everywhere() {
    let package = Package::new("wide-spines", SOURCE);
    let rounds = (0..50)
        .rev()
        .fold(0, |sum, left| (sum + round(1, left)) % 1_000_003);
    let expected = format!("{} {rounds}", round(1, 0));
    assert_eq!(expected, "4612 141150");
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), expected.as_str()),
            "{target}: {stderr}"
        );
    }
}

/// Programs that the fuzzer found. They build only the empty constructor, as
/// the element of a list.
#[test]
fn lists_of_only_the_empty_step_build_everywhere() {
    let repeated = Package::new(
        "wide-spine-repeated",
        r#"
        Steps : [End, Step(Nat, Nat, Steps)]

        main!(host) -> (
          args = host.args!()
          n = args.size()
          count = List.repeat(End, n + 6).fold(0, |count, each| count + 1)
          host.println!("${count}")
          host.exit!(0)
        )
        "#,
    );
    let mapped = Package::new(
        "wide-spine-mapped",
        r#"
        Held : [Free, Held(List(Bool), Nat, List(Nat), Held)]

        main!(host) -> (
          args = host.args!()
          n = args.size()
          count = List.range(n + 6).map(|at| Free).size()
          host.println!("${count}")
          host.exit!(0)
        )
        "#,
    );
    for package in [repeated, mapped] {
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &package.entry(), &[], b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), "7"),
                "{target}: {stderr}"
            );
        }
    }
}
