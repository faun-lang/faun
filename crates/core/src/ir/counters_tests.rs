use super::test_support::returned;
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId, counters, validate};

/// How many parameters each loop of the entry carries.
fn carried(p: &Program) -> Vec<usize> {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter_map(|op| match *op {
            Op::Loop { initial, .. } => Some(initial.len()),
            _ => None,
        })
        .collect()
}

/// How a round of [`walked`] steps and reads its counts.
#[derive(Clone, Copy)]
struct Round {
    /// What the count done goes up by.
    up: u64,
    /// Whether the sum reads the count left too.
    reads_left: bool,
}

/// A walk from `from` over `count` numbers, summing each, with the count
/// left tested against zero: at `from + count - 1` down to `from`.
fn walked(class: Class, from: u64, count: u64, round: Round) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let from = number(b, class, from);
        let count = number(b, class, count);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[from, count, zero], &[Class::Word], |b, now| {
            let (at, left, sum) = (now[0], now[1], now[2]);
            let none = number(b, class, 0);
            let done = b.compare(Relation::Equal, left, none);
            b.exit_if(done, |b| b.break_(&[sum]));
            let up = number(b, class, round.up);
            let one = number(b, class, 1);
            let next = b.binary(Binary::Add, at, up);
            let fewer = b.binary(Binary::Sub, left, one);
            let read = if round.reads_left { left } else { at };
            let sum = b.binary_at(Class::Word, Binary::Add, sum, read);
            b.continue_(&[next, fewer, sum]);
        });
        b.ret(&result);
    });
    p
}

fn number(b: &mut Builder, class: Class, value: u64) -> ValueId {
    if class == Class::Natural {
        b.natural(&value.into())
    } else {
        b.constant(class, value)
    }
}

const ONCE: Round = Round {
    up: 1,
    reads_left: false,
};

#[test]
fn walk_tests_its_count_done_against_where_it_ends() {
    for class in [Class::Word, Class::fixed(16)] {
        let source = walked(class, 5, 4, ONCE);
        validate(&source).unwrap();
        assert_eq!(carried(&source), [3]);
        let value = counters(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [2]);
        assert_eq!(returned(&value, value.entry()), [26u8.into()]);
    }
}

/// From the top of the word, the count done wraps past zero, and so does
/// where it ends.
#[test]
fn walk_wrapping_past_the_word_ends_where_it_did() {
    let source = walked(Class::Word, u64::MAX - 1, 4, ONCE);
    let value = counters(&source);
    assert_eq!(carried(&value), [2]);
    assert_eq!(
        returned(&value, value.entry()),
        returned(&source, source.entry())
    );
}

#[test]
fn count_left_read_by_more_than_its_test_is_carried() {
    let round = Round {
        up: 1,
        reads_left: true,
    };
    let value = counters(&walked(Class::Word, 5, 4, round));
    assert_eq!(carried(&value), [3]);
    assert_eq!(returned(&value, value.entry()), [10u8.into()]);
}

#[test]
fn counts_stepped_by_different_amounts_are_both_carried() {
    let round = Round {
        up: 2,
        reads_left: false,
    };
    let value = counters(&walked(Class::Word, 5, 4, round));
    assert_eq!(carried(&value), [3]);
    assert_eq!(returned(&value, value.entry()), [32u8.into()]);
}

#[test]
fn count_of_a_natural_is_carried() {
    let value = counters(&walked(Class::Natural, 5, 4, ONCE));
    assert_eq!(carried(&value), [3]);
}
