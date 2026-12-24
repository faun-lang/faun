use super::asked_again::asked_again;
use super::test_support::returned;
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId, validate};

/// What asks a second time whether the count is nothing.
#[derive(Clone, Copy)]
enum Second {
    /// The same question.
    Same,
    /// Whether it is something.
    Opposite,
    /// Whether the count is one.
    Other,
}

fn added(b: &mut Builder, value: ValueId, number: u64) {
    let number = b.constant(Class::Word, number);
    let sum = b.binary(Binary::Add, value, number);
    b.yield_(&[sum]);
}

/// Yields `made` and twenty where `count` answers `second`, or and one.
fn ask(b: &mut Builder, second: Second, count: ValueId, made: ValueId) {
    let [nothing, one] = [0, 1].map(|number| b.constant(Class::Word, number));
    let is_nothing = b.compare(Relation::Equal, count, nothing);
    let condition = match second {
        Second::Same => is_nothing,
        Second::Opposite => b.compare(Relation::Equal, is_nothing, nothing),
        Second::Other => b.compare(Relation::Equal, count, one),
    };
    let answer = b.if_(
        condition,
        &[Class::Word],
        |b| added(b, made, 20),
        |b| added(b, made, 1),
    );
    b.yield_(&answer);
}

/// A program adding ten to `count` unless it is nothing, then what
/// `between` makes of that, and, within a branch on whether it is less than
/// a hundred, asking a `second` time to add twenty or one.
fn asking_twice(
    count: u64,
    second: Second,
    between: impl FnOnce(&mut Builder, ValueId) -> ValueId,
) -> Program {
    let (mut p, main) = Program::new("main");
    let asking = p.declare("asking", &[Class::Word], &[Class::Word]);
    p.define(asking, |b, args| {
        let count = args[0];
        let nothing = b.constant(Class::Word, 0);
        let most = b.constant(Class::Word, 100);
        let is_nothing = b.compare(Relation::Equal, count, nothing);
        let first = b.if_(
            is_nothing,
            &[Class::Word],
            |b| b.yield_(&[count]),
            |b| added(b, count, 10),
        );
        let made = between(b, first[0]);
        let is_less = b.compare(Relation::Less, made, most);
        let answer = b.if_(
            is_less,
            &[Class::Word],
            |b| ask(b, second, count, made),
            |b| b.yield_(&[made]),
        );
        b.ret(&answer);
    });
    p.define(main, |b, _| {
        let count = b.constant(Class::Word, count);
        let answer = b.call_one(asking, &[count]);
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    p
}

fn branches(p: &Program) -> usize {
    p.bodies()
        .flat_map(|body| p.every(body))
        .filter(|op| matches!(op, Op::If { .. }))
        .count()
}

/// Each arm of the first branch holds the branch between, and the second is
/// taken in both.
#[test]
fn decides_a_condition_asked_again_within_another_branch() {
    for (second, expected) in [(Second::Same, [20u8, 18]), (Second::Opposite, [1, 37])] {
        for (count, expected) in [0, 7].into_iter().zip(expected) {
            let p = asking_twice(count, second, |_, first| first);
            assert_eq!(branches(&p), 3);
            let split = asked_again(&p, 64).expect("a condition asked again");
            validate(&split).unwrap();
            assert_eq!(branches(&split), 3);
            for p in [&p, &split] {
                assert_eq!(returned(p, p.entry()), [expected.into()]);
            }
        }
    }
}

#[test]
fn keeps_a_branch_whose_condition_is_not_asked_again() {
    assert!(asked_again(&asking_twice(7, Second::Other, |_, first| first), 64).is_none());
}

/// A loop is not written twice, nor is more than a test is worth.
#[test]
fn keeps_a_branch_with_too_much_between() {
    let summed = |sums: usize| {
        asking_twice(7, Second::Same, |b, first| {
            (0..sums).fold(first, |sum, _| b.binary(Binary::Add, sum, first))
        })
    };
    assert!(asked_again(&summed(2), 64).is_some());
    assert!(asked_again(&summed(40), 64).is_none());
    let looped = asking_twice(7, Second::Same, |b, first| {
        let once = |b: &mut Builder, params: &[ValueId]| b.break_(params);
        b.loop_(&[first], &[Class::Word], once)[0]
    });
    assert!(asked_again(&looped, 64).is_none());
}
