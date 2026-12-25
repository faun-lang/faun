use super::test_support::returned;
use super::whole_rounds::ask_totals;
use super::{Binary, Builder, Class, Program, Relation, ValueId, validate};

const W: Class = Class::Word;

/// Subtracts each of `steps` from `count`, after a test that the count isn't
/// zero, then continues the loop. Each failed test returns a different number.
fn take(b: &mut Builder, count: ValueId, sum: ValueId, steps: &[u64]) -> Vec<ValueId> {
    let zero = b.constant(W, 0);
    let none = b.compare(Relation::Equal, count, zero);
    b.if_(
        none,
        &[W],
        |b| {
            let left = b.constant(W, u64::try_from(steps.len()).unwrap());
            let failed = b.binary(Binary::Mul, sum, left);
            b.yield_(&[failed]);
        },
        |b| {
            let step = b.constant(W, steps[0]);
            let sum = b.binary(Binary::Add, sum, count);
            let fewer = b.binary(Binary::Sub, count, step);
            if steps.len() == 1 {
                b.continue_(&[fewer, sum]);
            } else {
                let results = take(b, fewer, sum, &steps[1..]);
                b.yield_(&results);
            }
        },
    )
}

/// Returns whether `ask_totals` rewrites a loop that subtracts `steps` in each
/// round. If it does, the results must stay the same.
fn check(count: u64, steps: &[u64]) -> bool {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = [b.constant(W, count), b.constant(W, 1)];
        let results = b.loop_(&start, &[W], |b, round| {
            let results = take(b, round[0], round[1], steps);
            b.break_(&results);
        });
        b.ret(&results);
    });
    validate(&p).unwrap();
    let Some(asked) = ask_totals(&p) else {
        return false;
    };
    validate(&asked).unwrap();
    assert_eq!(
        returned(&asked, main),
        returned(&p, main),
        "{count} {steps:?}"
    );
    // The remaining tests are in the copy for a small count, so there is
    // nothing left to rewrite.
    assert!(ask_totals(&asked).is_none());
    true
}

#[test]
fn asks_first_whether_a_round_has_all_it_takes() {
    for count in 0..12 {
        assert!(check(count, &[1, 1, 1, 1]));
    }
}

#[test]
fn leaves_a_count_that_is_not_taken_from_one_by_one() {
    assert!(!check(8, &[1, 2, 1]));
}

#[test]
fn leaves_two_tests() {
    assert!(!check(8, &[1, 1]));
}
