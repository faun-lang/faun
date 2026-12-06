use super::test_support::returned;
use super::{
    Binary, Builder, Class, Op, Program, Relation, ShapeId, ValueId, spread::spread, validate,
};

/// How many cells the entry builds.
fn built(p: &Program) -> usize {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter(|op| matches!(op, Op::Cell { .. }))
        .count()
}

/// A loop counting up from nought that leaves with a pair of the count and
/// its double where it reaches three, and with a bare cell of another tag
/// past ten; what follows adds the pair's two where the tag is the pair's.
fn left_with_a_pair() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let pair = b.shape(&[Class::Word, Class::Word]);
        let bare = b.shape(&[]);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[zero], &[Class::Cell], |b, state| {
            let three = b.constant(Class::Word, 3);
            let found = b.compare(Relation::Equal, state[0], three);
            b.exit_if(found, |b| {
                let double = b.binary(Binary::Add, state[0], state[0]);
                let created = b.cell(0, pair, &[state[0], double]);
                b.break_(&[created]);
            });
            let ten = b.constant(Class::Word, 10);
            let past = b.compare(Relation::Less, ten, state[0]);
            b.exit_if(past, |b| {
                let created = b.cell(1, bare, &[]);
                b.break_(&[created]);
            });
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next]);
        });
        let sum = summed(b, result[0], pair);
        b.ret(&[sum]);
    });
    p
}

/// The sum of the two fields of `result` where it is a pair, and 99 where
/// it is not.
fn summed(b: &mut Builder, result: ValueId, pair: ShapeId) -> ValueId {
    let tag = b.cell_tag(result);
    let zero = b.constant(Class::Word, 0);
    let paired = b.compare(Relation::Equal, tag, zero);
    let sum = b.if_(
        paired,
        &[Class::Word],
        |b| {
            let first = b.cell_field((Class::Word, pair), result, 0);
            let second = b.cell_field((Class::Word, pair), result, 1);
            let sum = b.binary(Binary::Add, first, second);
            b.yield_(&[sum]);
        },
        |b| {
            let none = b.constant(Class::Word, 99);
            b.yield_(&[none]);
        },
    );
    sum[0]
}

#[test]
fn a_cell_a_loop_leaves_with_only_to_be_taken_apart_is_never_built() {
    let source = left_with_a_pair();
    validate(&source).unwrap();
    assert_eq!(built(&source), 2);
    assert_eq!(returned(&source, source.entry()), [9u8.into()]);
    let spread = spread(&source);
    validate(&spread).unwrap();
    assert_eq!(built(&spread), 0);
    assert_eq!(returned(&spread, spread.entry()), [9u8.into()]);
}
