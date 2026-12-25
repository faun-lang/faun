use barb::Bounds;

use super::arm_sums::arm_sums;
use super::test_support::returned;
use super::{Binary, Builder, Class, Direction, Op, Program, Relation, ValueId, prune, validate};

const W: Class = Class::Word;

/// The class of a magnitude. It is much narrower than a word, so a sum of a few
/// magnitudes can't wrap.
const MAGNITUDE: Class = Class::Bounded(Bounds {
    low: 0,
    high: Some(1 << 40),
});

fn complement(b: &mut Builder, value: ValueId) -> ValueId {
    let ones = b.constant(W, u64::MAX);
    b.binary(Binary::Xor, value, ones)
}

/// Branches on the sign of `value`. The first arm gets the number itself. The
/// second gets `-value - 1`, which is the word with its bits flipped.
fn by_sign(
    b: &mut Builder,
    value: ValueId,
    positive: impl FnOnce(&mut Builder, ValueId) -> ValueId,
    negative: impl FnOnce(&mut Builder, ValueId) -> ValueId,
) -> ValueId {
    let tag = b.shift(W, Direction::Down, value, 63);
    let tag = b.fit_word(Class::fixed(1), tag);
    let zero = b.constant(Class::fixed(1), 0);
    let is_positive = b.compare(Relation::Equal, tag, zero);
    b.if_(
        is_positive,
        &[W],
        |b| {
            let magnitude = b.fit_word(MAGNITUDE, value);
            let answer = positive(b, magnitude);
            b.yield_(&[answer]);
        },
        |b| {
            let flipped = complement(b, value);
            let magnitude = b.fit_word(MAGNITUDE, flipped);
            let answer = negative(b, magnitude);
            b.yield_(&[answer]);
        },
    )[0]
}

fn positive(b: &mut Builder, magnitude: ValueId) -> ValueId {
    b.convert(W, magnitude)
}

fn negative(b: &mut Builder, magnitude: ValueId) -> ValueId {
    let word = b.convert(W, magnitude);
    complement(b, word)
}

fn successor(b: &mut Builder, value: ValueId) -> ValueId {
    let one = b.constant(MAGNITUDE, 1);
    b.binary_at(MAGNITUDE, Binary::Add, value, one)
}

/// Returns `-count`.
fn negated(b: &mut Builder, count: ValueId) -> ValueId {
    let zero = b.constant(MAGNITUDE, 0);
    let none = b.compare(Relation::Equal, count, zero);
    b.if_(
        none,
        &[W],
        |b| {
            let zero = b.constant(W, 0);
            b.yield_(&[zero]);
        },
        |b| {
            let one = b.constant(MAGNITUDE, 1);
            let less = b.binary_at(MAGNITUDE, Binary::Sub, count, one);
            let answer = negative(b, less);
            b.yield_(&[answer]);
        },
    )[0]
}

/// Returns `more - less`, computed from two subtractions that stop at zero.
fn difference(b: &mut Builder, more: ValueId, less: ValueId) -> ValueId {
    let below = b.binary_at(MAGNITUDE, Binary::Monus, less, more);
    let zero = b.constant(MAGNITUDE, 0);
    let none = b.compare(Relation::Equal, below, zero);
    b.if_(
        none,
        &[W],
        |b| {
            let above = b.binary_at(MAGNITUDE, Binary::Monus, more, less);
            let answer = positive(b, above);
            b.yield_(&[answer]);
        },
        |b| {
            let answer = negated(b, below);
            b.yield_(&[answer]);
        },
    )[0]
}

fn sum(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    by_sign(
        b,
        x,
        |b, m| {
            by_sign(
                b,
                y,
                |b, n| {
                    let sum = b.binary_at(MAGNITUDE, Binary::Add, m, n);
                    positive(b, sum)
                },
                |b, n| {
                    let n = successor(b, n);
                    difference(b, m, n)
                },
            )
        },
        |b, m| {
            by_sign(
                b,
                y,
                |b, n| {
                    let m = successor(b, m);
                    difference(b, n, m)
                },
                |b, n| {
                    let sum = b.binary_at(MAGNITUDE, Binary::Add, m, n);
                    let sum = successor(b, sum);
                    negative(b, sum)
                },
            )
        },
    )
}

fn product(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    let times = |b: &mut Builder, left, right| b.binary_at(MAGNITUDE, Binary::Mul, left, right);
    by_sign(
        b,
        x,
        |b, left| {
            by_sign(
                b,
                y,
                |b, right| {
                    let product = times(b, left, right);
                    positive(b, product)
                },
                |b, right| {
                    let right = successor(b, right);
                    let product = times(b, left, right);
                    negated(b, product)
                },
            )
        },
        |b, left| {
            let left = successor(b, left);
            by_sign(
                b,
                y,
                |b, right| {
                    let product = times(b, left, right);
                    negated(b, product)
                },
                |b, right| {
                    let right = successor(b, right);
                    let product = times(b, left, right);
                    positive(b, product)
                },
            )
        },
    )
}

/// Returns `x / 12`, rounded down.
fn quotient(b: &mut Builder, x: ValueId, _: ValueId) -> ValueId {
    let divided = |b: &mut Builder, m| {
        let twelve = b.constant(MAGNITUDE, 12);
        b.binary_at(MAGNITUDE, Binary::Div, m, twelve)
    };
    by_sign(
        b,
        x,
        |b, m| {
            let quotient = divided(b, m);
            positive(b, quotient)
        },
        |b, m| {
            let quotient = divided(b, m);
            negative(b, quotient)
        },
    )
}

/// Returns `x / 12`, rounded toward zero.
fn truncated(b: &mut Builder, x: ValueId, _: ValueId) -> ValueId {
    let divided = |b: &mut Builder, m| {
        let twelve = b.constant(MAGNITUDE, 12);
        b.binary_at(MAGNITUDE, Binary::Div, m, twelve)
    };
    by_sign(
        b,
        x,
        |b, m| {
            let quotient = divided(b, m);
            positive(b, quotient)
        },
        |b, m| {
            let m = successor(b, m);
            let quotient = divided(b, m);
            negated(b, quotient)
        },
    )
}

/// Returns `x + y` with its magnitude shifted right. `by` has the number of
/// bits for a positive and a negative sum.
fn moved(b: &mut Builder, [x, y]: [ValueId; 2], by: [u16; 2]) -> ValueId {
    let sum = b.binary(Binary::Add, x, y);
    by_sign(
        b,
        sum,
        |b, m| {
            let moved = b.shift(MAGNITUDE, Direction::Down, m, by[0]);
            positive(b, moved)
        },
        |b, m| {
            let moved = b.shift(MAGNITUDE, Direction::Down, m, by[1]);
            negative(b, moved)
        },
    )
}

fn eighth(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    moved(b, [x, y], [3, 3])
}

fn eighth_or_quarter(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    moved(b, [x, y], [3, 2])
}

fn distance(b: &mut Builder, x: ValueId, _: ValueId) -> ValueId {
    by_sign(b, x, positive, |b, m| {
        let m = successor(b, m);
        positive(b, m)
    })
}

/// Returns `x - y`, stopping at zero. No branch shows that `x` is at least `y`.
fn clamped(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    let [more, less] = [x, y].map(|value| b.convert(MAGNITUDE, value));
    let zero = b.constant(MAGNITUDE, 0);
    let none = b.compare(Relation::Equal, more, zero);
    b.if_(
        none,
        &[W],
        |b| {
            let zero = b.constant(W, 0);
            b.yield_(&[zero]);
        },
        |b| {
            let above = b.binary_at(MAGNITUDE, Binary::Monus, more, less);
            let answer = positive(b, above);
            b.yield_(&[answer]);
        },
    )[0]
}

const NUMBERS: [i64; 11] = [0, 1, -1, 2, -2, 11, 12, -12, -13, 100_003, -100_003];

/// Builds a program that combines the results of `calculate` for all pairs of
/// [`NUMBERS`] into one number.
fn calculating(calculate: fn(&mut Builder, ValueId, ValueId) -> ValueId) -> Program {
    let (mut p, main) = Program::new("main");
    let calculated = p.declare("calculated", &[W; 2], &[W]);
    p.define(calculated, |b, args| {
        let answer = calculate(b, args[0], args[1]);
        b.ret(&[answer]);
    });
    p.define(main, |b, _| {
        let mut digest = b.constant(W, 0);
        for x in NUMBERS {
            for y in NUMBERS {
                let args = [x, y].map(|number| b.constant(W, number.cast_unsigned()));
                let answer = b.call_one(calculated, &args);
                let base = b.constant(W, 1_000_003);
                digest = b.binary(Binary::Mul, digest, base);
                digest = b.binary(Binary::Add, digest, answer);
            }
        }
        b.ret(&[digest]);
    });
    p.bind_layout(super::Layout { word_bits: 64 }).unwrap();
    validate(&p).unwrap();
    p
}

#[test]
fn works_out_once_what_every_arm_comes_to() {
    for calculate in [sum, product, eighth] {
        let p = calculating(calculate);
        let once = prune(arm_sums(&p, 64).expect("arms that agree"));
        validate(&once).unwrap();
        assert!(!once.ops.iter().any(|op| matches!(op, Op::If { .. })));
        assert_eq!(returned(&once, once.entry()), returned(&p, p.entry()));
    }
}

#[test]
fn leaves_arms_that_come_to_different_numbers() {
    for calculate in [quotient, truncated, eighth_or_quarter, distance, clamped] {
        let p = calculating(calculate);
        if let Some(changed) = arm_sums(&p, 64) {
            assert!(changed.ops.iter().any(|op| matches!(op, Op::If { .. })));
            assert_eq!(returned(&changed, changed.entry()), returned(&p, p.entry()));
        }
    }
}
