use crate::ir::test_support::returned;
use crate::ir::{Binary, Builder, Class, Op, Program, Relation, ValueId, validate};

use super::{clip, index_sums};

/// How a round uses the sum, apart from as an index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reading {
    Index,
    /// The low word of the same natural is used on the other arm.
    LowWord,
    /// It converts the sum to a word even if the sum isn't below ten.
    Unguarded,
    /// It compares the sum with a natural that has no bound.
    AgainstNatural,
}

/// Returns a natural whose value the pass can't see: `word`, or its square,
/// which may be too large for a word.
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

/// Returns the number that a round adds if `sum` is at least ten.
fn past_ten(b: &mut Builder, reading: Reading, sum: ValueId, start: ValueId) -> ValueId {
    match reading {
        Reading::Index => b.constant(Class::Word, 0),
        Reading::LowWord => b.convert(Class::Word, start),
        Reading::Unguarded => b.convert(Class::Word, sum),
        Reading::AgainstNatural => b.compare(Relation::Less, sum, start),
    }
}

/// Adds up `start + i + 1` over three rounds, for each sum that is less than
/// ten.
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

/// The result must stay the same for any start, including an object and the
/// numbers on both sides of the limit. The start is limited once, before the
/// loop.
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

/// If a round reads a sum that may be large, or compares it with a number that
/// may be, the sum must be exact.
#[test]
fn leaves_a_sum_whose_size_is_read() {
    for reading in [Reading::Unguarded, Reading::AgainstNatural] {
        let p = indexed(7, false, reading);
        assert!(index_sums(&p, 64).is_none(), "{reading:?}");
    }
}

/// The square of the largest word has low word one. Clipping that
/// natural before reading the low word would change the answer.
#[test]
fn keeps_the_low_word_separate_from_the_clipped_index() {
    let p = indexed(u64::MAX, true, Reading::LowWord);
    let summed = index_sums(&p, 64).expect("two reads of one fixed input");
    validate(&summed).unwrap();
    assert_eq!(natural_sums(&summed), 0);
    assert_eq!(returned(&summed, summed.entry()), returned(&p, p.entry()));
    let body = summed.function(summed.entry()).body().unwrap();
    assert!(summed.walk(body).any(|(op, results)| {
        matches!(op, Op::Convert { value } if summed.class(*value) == Class::Natural)
            && summed.class(results[0]) == Class::Word
    }));
}
