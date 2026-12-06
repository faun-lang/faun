use super::test_support::returned;
use super::{Class, Op, Program, Relation, narrow::narrow, validate};

/// The classes each `if` of the entry answers at.
fn result_classes(p: &Program) -> Vec<Class> {
    let entry = p.function(p.entry()).body().unwrap();
    p.walk_within(entry)
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .flat_map(|(_, results)| results.iter().map(|&result| p.class(result)))
        .collect()
}

/// An `if` answering one of two bytes as a natural, read back as a byte,
/// and the same answer handed on as a natural beside it.
fn joined() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let five = b.constant(byte, 5);
        let nine = b.constant(byte, 9);
        let less = b.compare(Relation::Less, five, nine);
        let result = b.if_(
            less,
            &[Class::Natural],
            |b| {
                let bounded = b.convert(Class::Natural, five);
                b.yield_(&[bounded]);
            },
            |b| {
                let bounded = b.convert(Class::Natural, nine);
                b.yield_(&[bounded]);
            },
        );
        let back = b.convert(byte, result[0]);
        let seven = b.constant(byte, 7);
        let sum = b.binary(super::Binary::Add, back, seven);
        b.ret(&[sum]);
    });
    p
}

#[test]
fn a_natural_every_arm_makes_from_a_byte_is_answered_as_one() {
    let source = joined();
    validate(&source).unwrap();
    assert_eq!(result_classes(&source), [Class::Natural]);
    let bounded = narrow(&source);
    validate(&bounded).unwrap();
    assert_eq!(result_classes(&bounded), [Class::fixed(8)]);
    assert_eq!(returned(&bounded, bounded.entry()), [12u8.into()]);
}

/// The classes each loop of the entry leaves with.
fn left(p: &Program) -> Vec<Class> {
    let entry = p.function(p.entry()).body().unwrap();
    p.walk_within(entry)
        .filter(|(op, _)| matches!(op, Op::Loop { .. }))
        .flat_map(|(_, results)| results.iter().map(|&result| p.class(result)))
        .collect()
}

/// A loop counting a byte up to 9, leaving with it as a natural, read back
/// as a byte.
fn counted() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let zero = b.constant(byte, 0);
        let result = b.loop_(&[zero], &[Class::Natural], |b, state| {
            let nine = b.constant(byte, 9);
            let done = b.compare(Relation::Equal, state[0], nine);
            b.exit_if(done, |b| {
                let bounded = b.convert(Class::Natural, state[0]);
                b.break_(&[bounded]);
            });
            let one = b.constant(byte, 1);
            let next = b.binary(super::Binary::Add, state[0], one);
            b.continue_(&[next]);
        });
        let back = b.convert(byte, result[0]);
        b.ret(&[back]);
    });
    p
}

#[test]
fn a_natural_every_break_makes_from_a_byte_is_left_with_as_one() {
    let source = counted();
    validate(&source).unwrap();
    assert_eq!(left(&source), [Class::Natural]);
    let bounded = narrow(&source);
    validate(&bounded).unwrap();
    assert_eq!(left(&bounded), [Class::fixed(8)]);
    assert_eq!(returned(&bounded, bounded.entry()), [9u8.into()]);
}

/// The lesser of a word made a natural and a natural of any size, as a
/// list's length and a count taken from it are: answered as the word,
/// which it is no more than, and the natural read back from it.
fn least() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let five = b.constant(Class::Word, 5);
        let length = b.convert(Class::Natural, five);
        let max = b.constant(Class::Natural, u64::MAX);
        let count = b.binary(super::Binary::Add, max, max);
        let less = b.compare(Relation::Less, length, count);
        let result = b.if_(
            less,
            &[Class::Natural],
            |b| b.yield_(&[length]),
            |b| b.yield_(&[count]),
        );
        let back = b.convert(Class::Word, result[0]);
        b.ret(&[back]);
    });
    p
}

#[test]
fn the_lesser_of_a_word_and_a_natural_is_answered_as_a_word() {
    let source = least();
    validate(&source).unwrap();
    assert_eq!(result_classes(&source), [Class::Natural]);
    let bounded = narrow(&source);
    validate(&bounded).unwrap();
    assert_eq!(result_classes(&bounded), [Class::Word]);
    assert_eq!(returned(&bounded, bounded.entry()), [5u8.into()]);
}
