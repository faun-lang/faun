use super::test_support::returned;
use super::{
    Binary, Builder, Class, Program, Relation, ValueId, guarded_naturals::guarded_naturals,
    validate,
};

/// A natural nothing outside a loop knows the value of.
fn opaque(b: &mut Builder, value: u64) -> ValueId {
    let held = b.constant(Class::Word, value);
    let word = b.loop_(&[held], &[Class::Word], |b, state| b.break_(&[state[0]]))[0];
    b.convert(Class::Natural, word)
}

/// `at + 1` and `at` as a word where `at < bound`, and 0 where not.
fn guarded(bound: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let at = opaque(b, 5);
        let bound = b.constant(Class::Natural, bound);
        let below = b.compare(Relation::Less, at, bound);
        let answer = b.if_(
            below,
            &[Class::Word],
            |b| {
                let one = b.constant(Class::Natural, 1);
                let next = b.binary(Binary::Add, at, one);
                let next = b.convert(Class::Word, next);
                let word = b.convert(Class::Word, at);
                let sum = b.binary(Binary::Add, next, word);
                b.yield_(&[sum]);
            },
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
        );
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

/// Under `at < 100`, `at` is a number below 100, held fitted.
#[test]
fn reads_a_natural_below_a_small_bound_as_a_number() {
    let p = guarded(100);
    let narrowed = guarded_naturals(&p, 64).expect("the arm reads `at`");
    validate(&narrowed).unwrap();
    assert!(!narrowed.fitted.is_empty(), "{narrowed:?}");
    assert_eq!(returned(&narrowed, narrowed.entry()), [11u8.into()]);
}

/// A bound past half a word does not make `at` a number: a natural that
/// large is an object.
#[test]
fn leaves_a_natural_below_a_large_bound() {
    let p = guarded((1 << 63) + 1);
    assert!(guarded_naturals(&p, 64).is_none());
}
