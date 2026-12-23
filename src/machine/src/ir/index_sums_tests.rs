use crate::ir::test_support::returned;
use crate::ir::{Binary, Builder, Class, Op, Program, Relation, ValueId, validate};

use super::{clip, index_sums};

/// What a round reads its sum for beside the index it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reading {
    /// Nothing else.
    Index,
    /// The sum as a number where it was not found small.
    Unguarded,
    /// The sum against a bound no class limits.
    AgainstNatural,
}

/// A natural nothing outside a loop knows the value of: `word`, or where
/// `squared` its square, which no word holds.
fn opaque(b: &mut Builder, word: u64, squared: bool) -> ValueId {
    let word = b.constant(Class::Word, word);
    let word = b.loop_(&[word], &[Class::Word], |b, state| b.break_(&[state[0]]))[0];
    let natural = b.convert(Class::Natural, word);
    if squared {
        b.binary(Binary::Mul, natural, natural)
    } else {
        natural
    }
}

/// What a round adds where `sum` is not below ten.
fn past_ten(b: &mut Builder, reading: Reading, sum: ValueId, start: ValueId) -> ValueId {
    match reading {
        Reading::Index => b.constant(Class::Word, 0),
        Reading::Unguarded => b.convert(Class::Word, sum),
        Reading::AgainstNatural => b.compare(Relation::Less, sum, start),
    }
}

/// The sum over three rounds of `start + i + 1` where that is below ten.
fn indexed(start: u64, squared: bool, reading: Reading) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = opaque(b, start, squared);
        let zero = b.constant(Class::Word, 0);
        let states = [start, zero, zero];
        let total = b.loop_(&states, &[Class::Word], |b, state| {
            let [start, at, total] = *state else {
                unreachable!("the loop carries three values");
            };
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, at, three);
            b.exit_if(done, |b| b.break_(&[total]));
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            let step = b.fit_word(Class::fixed(8), next);
            let step = b.convert(Class::Natural, step);
            let sum = b.binary(Binary::Add, start, step);
            let ten = b.constant(Class::Natural, 10);
            let below = b.compare(Relation::Less, sum, ten);
            let read = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let read = b.convert(Class::Word, sum);
                    b.yield_(&[read]);
                },
                |b| {
                    let read = past_ten(b, reading, sum, start);
                    b.yield_(&[read]);
                },
            )[0];
            let total = b.binary(Binary::Add, total, read);
            b.continue_(&[start, next, total]);
        });
        b.ret(&total);
    });
    validate(&p).unwrap();
    p
}

fn natural_sums(p: &Program) -> usize {
    p.regions
        .ids()
        .flat_map(|region| p.walk(region))
        .filter(|(op, results)| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            ) && p.class(results[0]) == Class::Natural
        })
        .count()
}

/// A start of any size, an object's or one either side of the clip,
/// answers as it did, and is held clipped once, before the loop.
#[test]
fn adds_an_index_in_a_word_whatever_its_start() {
    let clip = clip(64);
    let starts = [0, 7, 9, 10, clip - 1, clip, clip + 1, u64::MAX];
    for (start, squared) in starts
        .into_iter()
        .map(|start| (start, false))
        .chain([(u64::MAX, true)])
    {
        let p = indexed(start, squared, Reading::Index);
        let summed = index_sums(&p, 64).expect("a sum only read as an index");
        validate(&summed).unwrap();
        assert_eq!(natural_sums(&p), 1);
        assert_eq!(natural_sums(&summed), 0);
        assert_eq!(
            returned(&summed, summed.entry()),
            returned(&p, p.entry()),
            "{start}"
        );
        let body = summed.function(summed.entry()).body().unwrap();
        let clips = summed.walk(body).filter(|(op, results)| {
            matches!(op, Op::If { .. }) && summed.class(results[0]) != Class::Word
        });
        assert_eq!(clips.count(), 1);
    }
}

/// A sum read as a number where it may be large, or compared with what may
/// be, has to be the sum.
#[test]
fn leaves_a_sum_whose_size_is_read() {
    for reading in [Reading::Unguarded, Reading::AgainstNatural] {
        let p = indexed(7, false, reading);
        assert!(index_sums(&p, 64).is_none(), "{reading:?}");
    }
}
