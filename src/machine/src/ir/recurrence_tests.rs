use super::test_support::returned;
use super::{Binary, Class, FunctionId, Op, Program, Relation, recurrence::carry, validate};

/// A weighted sum with steps of one and `stride`. Start near the limit
/// so that even a short run checks the wrapping of the result.
fn weighted(input: u64, stride: u64, calls_another: bool) -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    p.bind_word(super::WordWidth::new(64)).unwrap();
    let class = Class::fixed(64);
    let term = p.declare("weighted", &[class], &[class]);
    let other = p.external("other", &[], super::Returns::Values(&[class]));
    p.define(term, |b, args| {
        let n = args[0];
        let three = b.constant(class, 3);
        let small = b.compare(Relation::Less, n, three);
        let values = b.if_(
            small,
            &[class],
            |b| {
                let start = if calls_another {
                    b.call_one(other, &[])
                } else {
                    b.constant(class, u64::MAX)
                };
                let answer = b.binary(Binary::Sub, start, n);
                b.yield_(&[answer]);
            },
            |b| {
                let one = b.constant(class, 1);
                let offset = b.constant(class, stride);
                let left = b.binary(Binary::Sub, n, one);
                let right = b.binary(Binary::Sub, n, offset);
                let a = b.call_one(term, &[left]);
                let c = b.call_one(term, &[right]);
                let scaled = b.binary(Binary::Mul, a, three);
                let answer = b.binary(Binary::Add, scaled, c);
                b.yield_(&[answer]);
            },
        );
        b.ret(&values);
    });
    entry(&mut p, main, term, input);
    validate(&p).unwrap();
    (p, term)
}

fn entry(p: &mut Program, main: FunctionId, term: FunctionId, input: u64) {
    p.define(main, |b, _| {
        let n = b.constant(Class::fixed(64), input);
        let result = b.call_one(term, &[n]);
        let result = b.convert(Class::Word, result);
        b.ret(&[result]);
    });
}

#[test]
fn carries_earlier_terms_across_a_round() {
    for stride in [2, 3] {
        for n in 0..13 {
            let (source, term) = weighted(n, stride, false);
            let written = carry(&source).expect("an overlapping recurrence");
            validate(&written).unwrap();
            let body = written.function(term).body().unwrap();
            assert!(!written.every(body).any(|op| matches!(op, Op::Call { .. })));
            assert!(written.every(body).any(|op| matches!(op, Op::Loop { .. })));
            assert_eq!(
                returned(&source, source.entry()),
                returned(&written, written.entry())
            );
        }
    }
}

#[test]
fn keeps_calls_that_may_reenter_the_same_term_or_wrap() {
    for stride in [0, 4, u64::MAX] {
        assert!(carry(&weighted(6, stride, false).0).is_none());
    }
}

#[test]
fn keeps_calls_outside_the_recurrence_even_in_a_seed() {
    assert!(carry(&weighted(6, 3, true).0).is_none());
}
