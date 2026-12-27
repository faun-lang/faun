use super::test_support::returned;
use super::{
    Binary, Builder, Class, FunctionId, Op, Program, Relation, ValueId, recurrence::carry, validate,
};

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

fn negated_seed(b: &mut Builder<'_>, n: ValueId) -> ValueId {
    let class = Class::fixed(64);
    let two = b.constant(class, 2);
    let first = b.compare(Relation::Less, n, two);
    let start = b.if_(
        first,
        &[class],
        |b| {
            let zero = b.constant(class, 0);
            b.yield_(&[zero]);
        },
        |b| {
            let one = b.constant(class, 1);
            b.yield_(&[one]);
        },
    );
    b.binary(Binary::Sub, start[0], n)
}

/// The seeds are 0, -1, -1, -2 in wrapping arithmetic. Unfolding
/// f(n-1) + f(n-2) gives f(n-2) + 2*f(n-3) + f(n-4). Replacing
/// one f(n-3) with f(n-2) agrees through n = 4 but fails at n = 5.
fn expanded_sum(input: u64, middle: u64) -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    p.bind_word(super::WordWidth::new(64)).unwrap();
    let class = Class::fixed(64);
    let term = p.declare("sum", &[class], &[class]);
    p.define(term, |b, args| {
        let n = args[0];
        let four = b.constant(class, 4);
        let small = b.compare(Relation::Less, n, four);
        let values = b.if_(
            small,
            &[class],
            |b| {
                let seed = negated_seed(b, n);
                b.yield_(&[seed]);
            },
            |b| {
                let [first, second, third, fourth] = [2, middle, 3, 4].map(|distance| {
                    let by = b.constant(class, distance);
                    let index = b.binary(Binary::Sub, n, by);
                    b.call_one(term, &[index])
                });
                let left = b.binary(Binary::Add, first, second);
                let right = b.binary(Binary::Add, third, fourth);
                let sum = b.binary(Binary::Add, left, right);
                b.yield_(&[sum]);
            },
        );
        b.ret(&values);
    });
    entry(&mut p, main, term, input);
    validate(&p).unwrap();
    (p, term)
}

#[test]
fn shortens_a_sum_only_when_it_holds_beyond_the_seeds() {
    for (middle, depth) in [(3, 2), (2, 4)] {
        for n in 0..13 {
            let (source, term) = expanded_sum(n, middle);
            let written = carry(&source).unwrap();
            validate(&written).unwrap();
            let body = written.function(term).body().unwrap();
            let state = written.every(body).find_map(|op| match op {
                Op::Loop { initial, .. } => Some(initial.len()),
                _ => None,
            });
            assert_eq!(state, Some(1 + depth));
            assert_eq!(
                returned(&source, source.entry()),
                returned(&written, written.entry())
            );
        }
    }
}
