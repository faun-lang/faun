use super::test_support::returned;
use super::{Class, Op, Program, Relation, narrow::narrow, validate};

/// The classes each `if` of the entry answers at.
fn answered(p: &Program) -> Vec<Class> {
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
        let answer = b.if_(
            less,
            &[Class::Natural],
            |b| {
                let held = b.convert(Class::Natural, five);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.convert(Class::Natural, nine);
                b.yield_(&[held]);
            },
        );
        let back = b.convert(byte, answer[0]);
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
    assert_eq!(answered(&source), [Class::Natural]);
    let held = narrow(&source);
    validate(&held).unwrap();
    assert_eq!(answered(&held), [Class::fixed(8)]);
    assert_eq!(returned(&held, held.entry()), [12u8.into()]);
}
