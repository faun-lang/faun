use barb::Bounds;

use super::test_support::returned;
use super::{Binary, Class, Op, Program, ValueId, stepped::stepped, validate};

/// How a program takes the remainders of a number and the ones after it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    /// Of sums that cannot wrap, by a divisor it asks for.
    Stepping,
    /// Of sums in a word, which wrap.
    Wrapping,
    /// By a divisor it knows.
    Known,
    /// The first in a branch the others are outside.
    Apart,
}

const SMALL: Class = Class::Bounded(Bounds {
    low: 0,
    high: Some(1 << 20),
});

/// A function answering `value` that nothing reads through.
fn asked(p: &mut Program, name: &str, class: Class, value: u64) -> super::FunctionId {
    let function = p.declare(name, &[], &[class]);
    p.define(function, |b, _| {
        let value = b.constant(class, value);
        b.ret(&[value]);
    });
    function
}

/// The remainder of `number` by `divisor`, worked out in a branch.
fn in_a_branch(b: &mut super::Builder, number: ValueId, divisor: ValueId) -> ValueId {
    let one = b.constant(Class::Word, 1);
    let class = b.class(number);
    b.if_(
        one,
        &[class],
        |b| {
            let first = b.binary(Binary::Mod, number, divisor);
            b.yield_(&[first]);
        },
        |b| b.yield_(&[number]),
    )[0]
}

/// The remainders of `number` and the `further` after it by `divisor`,
/// twelve bits to each.
fn remainders(number: u64, divisor: u64, further: &[u64], taken: Taken) -> Program {
    let (mut p, main) = Program::new("main");
    let class = if taken == Taken::Wrapping {
        Class::Word
    } else {
        SMALL
    };
    let numbers = asked(&mut p, "number", class, number);
    let divisors = asked(&mut p, "divisor", class, divisor);
    p.define(main, |b, _| {
        let number = b.call_one(numbers, &[]);
        let divisor = if taken == Taken::Known {
            b.constant(class, divisor)
        } else {
            b.call_one(divisors, &[])
        };
        let first = if taken == Taken::Apart {
            in_a_branch(b, number, divisor)
        } else {
            b.binary(Binary::Mod, number, divisor)
        };
        let mut all = b.convert(Class::Word, first);
        for &by in further {
            let by = b.constant(class, by);
            let after = b.binary(Binary::Add, number, by);
            let remainder = b.binary(Binary::Mod, after, divisor);
            let remainder = b.convert(Class::Word, remainder);
            let room = b.constant(Class::Word, 1 << 12);
            let before = b.binary(Binary::Mul, all, room);
            all = b.binary(Binary::Add, before, remainder);
        }
        b.ret(&[all]);
    });
    validate(&p).unwrap();
    p
}

fn divisions(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    let is_remainder = |op: &Op| {
        matches!(
            op,
            Op::Binary {
                op: Binary::Mod,
                ..
            }
        )
    };
    p.every(body).filter(|op| is_remainder(op)).count()
}

#[test]
fn steps_to_the_remainders_one_and_two_past_another() {
    for (number, divisor) in [
        (7, 5),
        (8, 5),
        (9, 5),
        (3, 9),
        (4, 1),
        (6, 0),
        (0, 2),
        (5, 6),
    ] {
        let p = remainders(number, divisor, &[1, 2], Taken::Stepping);
        let stepped = stepped(&p, 64).expect("two remainders past the first");
        validate(&stepped).unwrap();
        assert_eq!(divisions(&stepped), 1);
        assert_eq!(
            returned(&stepped, stepped.entry()),
            returned(&p, p.entry()),
            "{number} by {divisor}"
        );
    }
}

#[test]
fn steps_from_the_nearest_remainder() {
    let p = remainders(7, 5, &[2, 4, 7], Taken::Stepping);
    let stepped = stepped(&p, 64).expect("two steps, and two more");
    validate(&stepped).unwrap();
    assert_eq!(divisions(&stepped), 2);
    assert_eq!(returned(&stepped, stepped.entry()), returned(&p, p.entry()));
}

#[test]
fn divides_where_a_step_would_not_say() {
    assert!(stepped(&remainders(7, 5, &[3], Taken::Stepping), 64).is_none());
    assert!(stepped(&remainders(7, 5, &[1], Taken::Wrapping), 64).is_none());
    assert!(stepped(&remainders(7, 5, &[1], Taken::Known), 64).is_none());
    assert!(stepped(&remainders(7, 5, &[1], Taken::Apart), 64).is_none());
    assert!(stepped(&remainders(7, 5, &[1], Taken::Stepping), 16).is_none());
}
