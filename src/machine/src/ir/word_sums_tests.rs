use crate::ir::test_support::returned;
use crate::ir::{Binary, Builder, Class, Op, Program, Relation, ValueId, optimize, validate};

/// A word nothing knows the value of.
fn opaque(b: &mut Builder, value: u64) -> ValueId {
    let class = Class::fixed(64);
    let value = b.constant(class, value);
    b.loop_(&[value], &[class], |b, state| b.break_(&[state[0]]))[0]
}

/// What a program does with a sum beside comparing it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Saturated,
    Compared,
    Kept,
}

/// The answers of `sum < limit`, `limit < sum` and `sum == limit`, as the
/// bits of one number.
fn compared(
    addends: [u64; 2],
    limit: impl FnOnce(&mut Builder) -> ValueId,
    reading: Reading,
) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let [first, second] = addends.map(|value| {
            let word = opaque(b, value);
            b.convert(Class::Natural, word)
        });
        let limit = limit(b);
        let sum = b.binary(Binary::Add, first, second);
        if reading == Reading::Saturated {
            let overflow = b.compare(Relation::Less, limit, sum);
            let value = b.if_one(
                overflow,
                Class::Word,
                |b| b.constant(Class::Word, u64::MAX),
                |b| b.convert(Class::Word, sum),
            );
            b.ret(&[value]);
            return;
        }
        let mut answers = vec![
            b.compare(Relation::Less, sum, limit),
            b.compare(Relation::Less, limit, sum),
            b.compare(Relation::Equal, sum, limit),
        ];
        if reading == Reading::Kept {
            let half = b.constant(Class::Natural, 2);
            let half = b.binary(Binary::Div, sum, half);
            answers.push(b.fit_word(Class::Word, half));
        }
        let mut all = b.constant(Class::Word, 0);
        for answer in answers {
            let two = b.constant(Class::Word, 2);
            let shifted = b.binary(Binary::Mul, all, two);
            all = b.binary(Binary::Add, shifted, answer);
        }
        b.ret(&[all]);
    });
    validate(&p).unwrap();
    p
}

fn largest(b: &mut Builder) -> ValueId {
    b.constant(Class::Natural, u64::MAX)
}

#[test]
fn compares_a_sum_with_the_largest_word() {
    let max = u64::MAX;
    for addends in [
        [0, 0],
        [max, 0],
        [0, max],
        [max, 1],
        [max - 1, 1],
        [max, max],
        [1 << 63, 1 << 63],
    ] {
        let p = compared(addends, largest, Reading::Saturated);
        let test = optimize(&p, 64);
        validate(&test).unwrap();
        assert!(
            !test.ops.iter().any(
                |op| matches!(op, Op::Compare {left, ..} if test.class(*left) == Class::Natural)
            )
        );
        assert_eq!(returned(&test, test.entry()), returned(&p, p.entry()));
        let p = compared(addends, largest, Reading::Compared);
        let apart = optimize(&p, 64);
        validate(&apart).unwrap();
        assert_eq!(
            returned(&apart, apart.entry()),
            returned(&p, p.entry()),
            "{addends:?}"
        );
    }
}

/// Nothing is below what is left where an addend passes the limit.
#[test]
fn compares_a_sum_with_a_limit_an_addend_may_pass() {
    for (addends, answer) in [([8, 0], 0u8), ([0, 8], 0), ([3, 4], 0), ([3, 3], 1)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let [first, second, limit] = [addends[0], addends[1], 7].map(|value| {
                let word = opaque(b, value);
                b.convert(Class::Natural, word)
            });
            let sum = b.binary(Binary::Add, first, second);
            let below = b.compare(Relation::Less, sum, limit);
            b.ret(&[below]);
        });
        validate(&p).unwrap();
        let apart = optimize(&p, 64);
        validate(&apart).unwrap();
        assert_eq!(
            returned(&apart, apart.entry()),
            [answer.into()],
            "{addends:?}"
        );
    }
}

/// Whether a sum is above a limit smaller than an addend may be is not asked
/// of what is left, which is zero for each such addend.
#[test]
fn preserves_a_limit_an_addend_may_pass() {
    let limit = |b: &mut Builder| {
        let word = opaque(b, 7);
        b.convert(Class::Natural, word)
    };
    let p = compared([8, 0], limit, Reading::Compared);
    let apart = optimize(&p, 64);
    validate(&apart).unwrap();
    assert_eq!(returned(&apart, apart.entry()), returned(&p, p.entry()));
}

#[test]
fn preserves_a_sum_read_for_more_than_its_order() {
    let p = compared([1, 2], largest, Reading::Kept);
    let apart = optimize(&p, 64);
    validate(&apart).unwrap();
    assert_eq!(returned(&apart, apart.entry()), returned(&p, p.entry()));
}
