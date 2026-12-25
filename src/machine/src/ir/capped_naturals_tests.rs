use num_bigint::BigUint;

use super::capped_naturals::capped_naturals;
use super::test_support::returned;
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId, validate};

const LENGTH: u64 = 10;
const BELOW: Class = Class::Bounded(barb::Bounds {
    low: 0,
    high: Some(LENGTH - 1),
});
const UP_TO: Class = Class::Bounded(barb::Bounds {
    low: 0,
    high: Some(LENGTH),
});

/// What the loop answers where the position is not below the length.
type End = fn(&mut Builder, ValueId, ValueId) -> ValueId;

/// Goes from `start` up to the length, summing the positions, then adds what
/// `end` makes of the last position and the length.
fn walk(start: &BigUint, end: End) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = b.natural(start);
        let zero = b.constant(Class::Word, 0);
        let start = b.loop_(&[start], &[Class::Natural], |b, now| b.break_(&[now[0]]))[0];
        let sum = b.loop_(&[start, zero], &[Class::Word], |b, now| {
            let [at, sum] = [now[0], now[1]];
            let length = b.constant(UP_TO, LENGTH);
            let length = b.convert(Class::Natural, length);
            let below = b.compare(Relation::Less, at, length);
            let ended = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let index = b.fit_word(BELOW, at);
                    let one = b.constant(BELOW, 1);
                    let next = b.binary_at(UP_TO, Binary::Add, index, one);
                    let next = b.convert(Class::Natural, next);
                    let index = b.convert(Class::Word, index);
                    let sum = b.binary(Binary::Add, sum, index);
                    b.continue_(&[next, sum]);
                },
                |b| {
                    let answer = end(b, at, length);
                    b.yield_(&[answer]);
                },
            )[0];
            let total = b.binary(Binary::Add, sum, ended);
            b.break_(&[total]);
        });
        b.ret(&sum);
    });
    validate(&p).unwrap();
    p
}

/// The position where it is the length, and 100 where it is past it.
fn where_it_ended(b: &mut Builder, at: ValueId, length: ValueId) -> ValueId {
    let same = b.compare(Relation::Equal, at, length);
    b.if_(
        same,
        &[Class::Word],
        |b| {
            let at = b.convert(UP_TO, at);
            let at = b.convert(Class::Word, at);
            b.yield_(&[at]);
        },
        |b| {
            let past = b.constant(Class::Word, 100);
            b.yield_(&[past]);
        },
    )[0]
}

fn starts() -> [BigUint; 8] {
    let half = BigUint::from(1u8) << 63usize;
    [
        0u8.into(),
        7u8.into(),
        10u8.into(),
        11u8.into(),
        &half - 1u8,
        half.clone(),
        &half + 7u8,
        // Its low bits are a position in the list.
        (BigUint::from(1u8) << 64usize) + 7u8,
    ]
}

#[test]
fn holds_a_position_that_starts_at_any_size_as_a_number() {
    for start in starts() {
        let p = walk(&start, where_it_ended);
        let capped = capped_naturals(&p, 64).expect("a position to hold");
        validate(&capped).unwrap();
        let held = capped.ops.iter().any(|op| match *op {
            Op::Loop { body, .. } => {
                let params = capped.values(capped.region(body).params);
                params.len() == 2 && capped.class(params[0]) != Class::Natural
            }
            _ => false,
        });
        assert!(held, "{capped:?}");
        assert_eq!(
            returned(&capped, capped.entry()),
            returned(&p, p.entry()),
            "{start}"
        );
        assert!(capped_naturals(&capped, 64).is_none());
    }
}

/// The low bits of a large position tell it from another.
#[test]
fn leaves_a_position_read_where_it_may_be_large() {
    let p = walk(&7u8.into(), |b, at, _| b.convert(Class::Word, at));
    assert!(capped_naturals(&p, 64).is_none());
}

/// Two large naturals compare with a large number in different ways.
#[test]
fn leaves_a_position_compared_with_a_large_number() {
    let p = walk(&7u8.into(), |b, at, _| {
        let large = b.natural(&(BigUint::from(1u8) << 70usize));
        b.compare(Relation::Less, at, large)
    });
    assert!(capped_naturals(&p, 64).is_none());
}
