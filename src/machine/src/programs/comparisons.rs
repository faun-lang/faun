//! Naturals that are only compared, which can be passed as words, and similar
//! ones that have to stay naturals.

use crate::ir::{Binary, Class, FunctionId, Program, Relation};

/// Returns 1 if the first number is less, 2 if it is greater and 3 if they are
/// equal. A wrong comparison, for example one that is signed, then changes the
/// result.
fn ordering(p: &mut Program) -> FunctionId {
    let order = p.declare("order", &[Class::Natural; 2], &[Class::Word]);
    p.define(order, |b, args| {
        let less = b.compare(Relation::Less, args[0], args[1]);
        b.if_(
            less,
            &[],
            |b| {
                let one = b.constant(Class::Word, 1);
                b.ret(&[one]);
            },
            |b| {
                let equal = b.compare(Relation::Equal, args[0], args[1]);
                let two = b.constant(Class::Word, 2);
                let result = b.binary(Binary::Add, equal, two);
                b.ret(&[result]);
            },
        );
    });
    order
}

/// Every call compares numbers of 64 bits, so `order` can take two words.
/// Returns the program, whose result is 3, and `order`.
#[must_use]
pub fn of_words() -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    let order = ordering(&mut p);
    p.define(main, |b, _| {
        let mut passes = b.constant(Class::Word, 0);
        for (a, c, expected) in [
            (0, u64::MAX, 1),
            (1 << 63, (1 << 63) - 1, 2),
            (u64::MAX, u64::MAX, 3),
        ] {
            let word = b.constant(Class::fixed(64), a);
            let a = b.convert(Class::Natural, word);
            let c = b.constant(Class::Natural, c);
            let got = b.call_one(order, &[a, c]);
            let expected = b.constant(Class::Word, expected);
            let pass = b.compare(Relation::Equal, got, expected);
            passes = b.binary(Binary::Add, passes, pass);
        }
        b.ret(&[passes]);
    });
    (p, order)
}

/// One call compares a number that doesn't fit in a word, so the parameters
/// stay naturals. The program returns 5.
#[must_use]
pub fn one_past_a_word() -> Program {
    let (mut p, main) = Program::new("main");
    let order = ordering(&mut p);
    p.define(main, |b, _| {
        let small = b.constant(Class::Natural, 42);
        let first = b.call_one(order, &[small, small]);
        let big = b.natural(&(num_bigint::BigUint::from(1u8) << 96usize));
        let second = b.call_one(order, &[big, small]);
        let result = b.binary(Binary::Add, first, second);
        b.ret(&[result]);
    });
    p
}

/// One of the compared parameters is also returned, so it stays a natural. The
/// program returns 1.
#[must_use]
pub fn a_compared_peer_escapes() -> Program {
    let (mut p, main) = Program::new("main");
    let select = p.declare("select", &[Class::Natural; 2], &[Class::Natural]);
    p.define(select, |b, args| {
        let less = b.compare(Relation::Less, args[0], args[1]);
        b.if_(
            less,
            &[],
            |b| {
                let one = b.constant(Class::Natural, 1);
                b.ret(&[one]);
            },
            |b| b.ret(&[args[0]]),
        );
    });
    p.define(main, |b, _| {
        let large = b.constant(Class::Natural, u64::MAX);
        let small = b.constant(Class::Natural, 42);
        let result = b.call_one(select, &[large, small]);
        let got = b.compare(Relation::Equal, result, large);
        b.ret(&[got]);
    });
    p
}
