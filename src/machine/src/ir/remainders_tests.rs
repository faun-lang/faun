use super::test_support::returned;
use super::{Binary, Class, Op, Program, remainders::remainders, validate};

fn checked(source: &Program) -> Program {
    validate(source).unwrap();
    let result = remainders(source, 16);
    validate(&result).unwrap();
    assert_eq!(
        returned(source, source.entry()),
        returned(&result, result.entry())
    );
    result
}

fn divisions(p: &Program) -> usize {
    p.every(p.function(p.entry()).body().unwrap())
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Div | Binary::Mod,
                    ..
                }
            )
        })
        .count()
}

/// Builds a program that applies `first` and `second` to 47 and `divisor`, and
/// combines the results.
fn both(first: Binary, second: Binary, divisor: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let dividend = b.constant(Class::fixed(16), 47);
        let divisor = b.constant(Class::fixed(16), divisor);
        let first = b.binary(first, dividend, divisor);
        let second = b.binary(second, dividend, divisor);
        let shifted = b.binary(Binary::Mul, first, dividend);
        let sum = b.binary(Binary::Add, shifted, second);
        b.ret(&[sum]);
    });
    p
}

#[test]
fn computes_remainder_from_quotient_in_either_order() {
    for divisor in [0, 1, 5, 47, 48] {
        for (first, second) in [(Binary::Mod, Binary::Div), (Binary::Div, Binary::Mod)] {
            let result = checked(&both(first, second, divisor));
            assert_eq!(divisions(&result), 1, "{first:?} by {divisor}");
        }
    }
}

#[test]
fn divides_twice_for_two_quotients() {
    let result = checked(&both(Binary::Div, Binary::Div, 5));
    assert_eq!(divisions(&result), 2);
}

/// Only one arm needs the quotient, so it isn't computed before the branch.
#[test]
fn divides_again_for_a_quotient_in_a_branch() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let dividend = b.constant(Class::Word, 47);
        let divisor = b.constant(Class::Word, 5);
        let remainder = b.binary(Binary::Mod, dividend, divisor);
        let chosen = b.if_(
            remainder,
            &[Class::Word],
            |b| {
                let quotient = b.binary(Binary::Div, dividend, divisor);
                b.yield_(&[quotient]);
            },
            |b| b.yield_(&[dividend]),
        )[0];
        let sum = b.binary(Binary::Add, chosen, remainder);
        b.ret(&[sum]);
    });
    let result = checked(&p);
    assert_eq!(divisions(&result), 2);
}

#[test]
fn divides_naturals_twice() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let dividend = b.constant(Class::Natural, 47);
        let divisor = b.constant(Class::Natural, 5);
        let remainder = b.binary(Binary::Mod, dividend, divisor);
        let quotient = b.binary(Binary::Div, dividend, divisor);
        let sum = b.binary(Binary::Add, quotient, remainder);
        let sum = b.convert(Class::Word, sum);
        b.ret(&[sum]);
    });
    let result = checked(&p);
    assert_eq!(divisions(&result), 2);
}

#[test]
fn divides_numbers_wider_than_a_word_twice() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let dividend = b.constant(Class::fixed(32), 470_000);
        let divisor = b.constant(Class::fixed(32), 5);
        let remainder = b.binary(Binary::Mod, dividend, divisor);
        let quotient = b.binary(Binary::Div, dividend, divisor);
        let sum = b.binary(Binary::Add, quotient, remainder);
        let sum = b.convert(Class::Word, sum);
        b.ret(&[sum]);
    });
    let result = checked(&p);
    assert_eq!(divisions(&result), 2);
}

/// The quotient is a word, and the dividend has a narrower class. The rewrite
/// must not give the quotient the narrower one.
#[test]
fn computes_remainder_of_narrow_numbers_from_a_quotient_held_as_a_word() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let dividend = b.constant(Class::fixed(16), 47);
        let divisor = b.constant(Class::fixed(16), 5);
        let quotient = b.binary_at(Class::Word, Binary::Div, dividend, divisor);
        let remainder = b.binary_at(Class::Word, Binary::Mod, dividend, divisor);
        let sum = b.binary(Binary::Add, quotient, remainder);
        b.ret(&[sum]);
    });
    let result = checked(&p);
    assert_eq!(divisions(&result), 1);
}

/// The divisor is larger than the dividend, so the product of the quotient and
/// the divisor is zero. The dividend's class doesn't include zero.
#[test]
fn takes_a_product_below_the_dividends_least() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let at_least_one = Class::Bounded(barb::Bounds {
            low: 1,
            high: Some(1000),
        });
        let dividend = b.constant(at_least_one, 1);
        let divisor = b.constant(at_least_one.down_to_zero(), 10);
        let quotient = b.binary_at(at_least_one.down_to_zero(), Binary::Div, dividend, divisor);
        let remainder = b.binary_at(at_least_one, Binary::Mod, dividend, divisor);
        let sum = b.binary_at(Class::fixed(16), Binary::Add, quotient, remainder);
        b.ret(&[sum]);
    });
    let result = checked(&p);
    assert_eq!(divisions(&result), 1);
}
