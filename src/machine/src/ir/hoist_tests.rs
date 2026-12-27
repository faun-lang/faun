use barb::Bounds;

use super::test_support::returned;
use super::{
    Binary, Builder, Class, Layout, Op, Program, Relation, ValueId, hoist::hoist, validate,
};

/// The form of a loop that adds up a number each round.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Round {
    /// The test yields the sum, and the loop breaks with the result, as in
    /// lowered code. The number added is a quotient of two values that don't
    /// change.
    Answering,
    /// The arm that is done breaks directly.
    Breaking,
    /// The test's result is returned from the function.
    Returning,
    /// The arm that is done is the second one.
    DoneSecond,
    /// The other arm of the first test makes a second test, of whether the
    /// count is over a cap.
    TestedTwice,
    /// The number added is divided three times by this constant.
    ByAConstant(u64),
    /// The divisor is the next count, which changes every round.
    ByTheCount,
    AfterACall,
    /// The number added is a sum, which is cheap, instead of a quotient.
    Summing,
}

/// The values from outside the loop that a round reads.
#[derive(Clone, Copy)]
struct Outside {
    rounds: ValueId,
    cap: ValueId,
    number: ValueId,
    asked: super::FunctionId,
}

/// Writes the work of a round: computes a number, adds it and continues.
fn work(b: &mut Builder, state: &[ValueId], outside: Outside, round: Round) {
    let [index, sum, by] = [state[0], state[1], state[2]];
    let one = b.constant(Class::Word, 1);
    let next = b.binary(Binary::Add, index, one);
    if round == Round::AfterACall {
        b.call_one(outside.asked, &[]);
    }
    let added = match round {
        Round::Summing => b.binary(Binary::Add, outside.number, by),
        Round::ByAConstant(divisor) => {
            let divisor = b.constant(Class::Word, divisor);
            (0..3).fold(outside.number, |number, _| {
                b.binary(Binary::Div, number, divisor)
            })
        }
        Round::ByTheCount => b.binary(Binary::Div, outside.number, next),
        _ => b.binary(Binary::Div, outside.number, by),
    };
    let sum = b.binary(Binary::Add, sum, added);
    b.continue_(&[next, sum, by]);
}

/// Writes a round: the test of whether the loop is done, and the work.
fn round(b: &mut Builder, state: &[ValueId], outside: Outside, round: Round) {
    let (index, sum) = (state[0], state[1]);
    match round {
        Round::Breaking => {
            let done = b.compare(Relation::Equal, index, outside.rounds);
            b.if_(
                done,
                &[],
                |b| b.break_(&[sum]),
                |b| work(b, state, outside, round),
            );
        }
        Round::DoneSecond => {
            let more = b.compare(Relation::Less, index, outside.rounds);
            let answered = b.if_(
                more,
                &[Class::Word],
                |b| work(b, state, outside, round),
                |b| b.yield_(&[sum]),
            );
            b.break_(&answered);
        }
        _ => {
            let done = b.compare(Relation::Equal, index, outside.rounds);
            let answered = b.if_(
                done,
                &[Class::Word],
                |b| b.yield_(&[sum]),
                |b| {
                    if round == Round::TestedTwice {
                        capped(b, state, outside);
                    } else {
                        work(b, state, outside, round);
                    }
                },
            );
            leave(b, &answered, round);
        }
    }
}

fn leave(b: &mut Builder, answered: &[ValueId], round: Round) {
    if round == Round::Returning {
        b.ret(answered);
    } else {
        b.break_(answered);
    }
}

/// Writes the second test of a round and the work. If the count is over the
/// cap, the test yields the sum plus one.
fn capped(b: &mut Builder, state: &[ValueId], outside: Outside) {
    let (index, sum) = (state[0], state[1]);
    let one = b.constant(Class::Word, 1);
    let next = b.binary(Binary::Add, index, one);
    let past = b.compare(Relation::Less, outside.cap, next);
    let answered = b.if_(
        past,
        &[Class::Word],
        |b| {
            let more = b.binary(Binary::Add, sum, one);
            b.yield_(&[more]);
        },
        |b| work(b, state, outside, Round::TestedTwice),
    );
    b.yield_(&answered);
}

/// A loop with the form `like`, with `rounds` rounds and the numbers 1000 and
/// 7.
fn adding(rounds: u64, like: Round) -> Program {
    adding_to(rounds, 1000, like)
}

/// Like [`adding`], with a cap on the count.
fn adding_to(rounds: u64, cap: u64, like: Round) -> Program {
    let (mut p, main) = Program::new("main");
    let asked: Vec<_> = [
        ("rounds", rounds),
        ("number", 1000),
        ("by", 7),
        ("cap", cap),
    ]
    .into_iter()
    .map(|(name, value)| {
        let function = p.declare(name, &[], &[Class::Word]);
        p.define(function, |b, _| {
            let value = b.constant(Class::Word, value);
            b.ret(&[value]);
        });
        function
    })
    .collect();
    p.define(main, |b, _| {
        let outside = Outside {
            rounds: b.call_one(asked[0], &[]),
            cap: b.call_one(asked[3], &[]),
            number: b.call_one(asked[1], &[]),
            asked: asked[0],
        };
        let by = b.call_one(asked[2], &[]);
        let zero = b.constant(Class::Word, 0);
        let answers: &[Class] = if like == Round::Returning {
            &[]
        } else {
            &[Class::Word]
        };
        let sum = b.loop_(&[zero, zero, by], answers, |b, state| {
            round(b, state, outside, like);
        });
        if like != Round::Returning {
            b.ret(&sum);
        }
    });
    validate(&p).unwrap();
    p
}

const fn divides(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary {
            op: Binary::Div,
            ..
        }
    )
}

const fn takes_a_remainder(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary {
            op: Binary::Mod,
            ..
        }
    )
}

/// Returns how many quotients the loops of `p` contain.
fn divided_each_round(p: &Program) -> usize {
    each_round(p, divides)
}

/// Returns how many instructions in the loops of `p` match `count`.
fn each_round(p: &Program, count: fn(&Op) -> bool) -> usize {
    p.ops
        .iter()
        .filter_map(|op| match *op {
            Op::Loop { body, .. } => Some(p.every(body).filter(|op| count(op)).count()),
            _ => None,
        })
        .sum()
}

#[test]
fn hoists_a_quotient_of_steady_numbers_under_the_loops_test() {
    for like in [
        Round::Answering,
        Round::Breaking,
        Round::DoneSecond,
        Round::Returning,
    ] {
        for rounds in [0, 1, 3] {
            let p = adding(rounds, like);
            assert_eq!(divided_each_round(&p), 1);
            let hoisted = hoist(&p, 64).expect("a quotient every round takes alike");
            validate(&hoisted).unwrap();
            assert_eq!(divided_each_round(&hoisted), 0);
            assert_eq!(hoisted.ops.iter().filter(|op| divides(op)).count(), 1);
            assert_eq!(returned(&hoisted, hoisted.entry()), returned(&p, p.entry()));
        }
    }
}

/// If either test stops the loop in the first round, the program returns that
/// test's result without dividing.
#[test]
fn hoists_under_each_test_a_round_makes_before_its_work() {
    for (rounds, cap) in [(5, 1000), (5, 2), (5, 0), (0, 0)] {
        let p = adding_to(rounds, cap, Round::TestedTwice);
        let hoisted = hoist(&p, 64).expect("a quotient every round takes alike");
        validate(&hoisted).unwrap();
        assert_eq!(divided_each_round(&hoisted), 0);
        assert_eq!(
            returned(&hoisted, hoisted.entry()),
            returned(&p, p.entry()),
            "{rounds} rounds capped at {cap}"
        );
    }
}

#[test]
fn leaves_what_a_round_changes_or_may_not_reach() {
    assert!(hoist(&adding(3, Round::ByTheCount), 64).is_none());
    assert!(hoist(&adding(3, Round::AfterACall), 64).is_none());
}

/// Division by a power of two is a shift, which isn't worth moving.
#[test]
fn hoists_quotients_by_a_constant_that_each_take_a_product() {
    let p = adding(3, Round::ByAConstant(7));
    let hoisted = hoist(&p, 64).expect("quotients every round takes alike");
    validate(&hoisted).unwrap();
    assert_eq!(divided_each_round(&hoisted), 0);
    assert_eq!(returned(&hoisted, hoisted.entry()), returned(&p, p.entry()));
    assert!(hoist(&adding(3, Round::ByAConstant(8)), 64).is_none());
}

/// Moving a sum would save one instruction and take a register for the whole
/// loop.
#[test]
fn leaves_what_costs_little() {
    assert!(hoist(&adding(3, Round::Summing), 64).is_none());
}

/// On a machine with 16-bit words, the second copy of the tests would take more
/// bytes than it is worth.
#[test]
fn leaves_the_loops_of_a_small_word() {
    let p = adding(3, Round::Answering);
    assert_eq!(divided_each_round(&super::optimize(&p, 16)), 1);
    assert_eq!(divided_each_round(&super::optimize(&p, 64)), 0);
}

/// The way a loop takes a remainder. The dividend is the count plus three,
/// unless noted.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Remainder {
    /// The divisor is set before the loop, and the count goes up by one.
    Stepped,
    Neighbors(u64),
    ByTwos,
    /// The divisor is the next count.
    ByTheCount,
    /// The loop also takes the quotient.
    WithAQuotient,
    /// The dividend is the count itself. The divisor is one less than the
    /// number from before the loop, subtracted again in each round. The loop
    /// takes the remainder and the quotient.
    ByOneLess,
    /// Like `ByOneLess`, but the divisor is the sum of the number and the
    /// count.
    ByASum,
}

const SMALL: Class = Class::Bounded(Bounds::new(0, Some(1 << 20)));

/// Writes a round that takes a remainder and adds it to the result as a decimal
/// digit.
fn remaining(b: &mut Builder, state: &[ValueId], divisor: ValueId, like: Remainder) {
    let (index, digits) = (state[0], state[1]);
    let step = b.constant(SMALL, if like == Remainder::ByTwos { 2 } else { 1 });
    let next = b.binary_at(SMALL, Binary::Add, index, step);
    let three = b.constant(SMALL, 3);
    let past = match like {
        Remainder::ByOneLess | Remainder::ByASum => index,
        _ => b.binary_at(SMALL, Binary::Add, index, three),
    };
    let by = match like {
        Remainder::ByTheCount => next,
        Remainder::ByOneLess => {
            let one = b.constant(SMALL, 1);
            b.binary_at(SMALL, Binary::Monus, divisor, one)
        }
        Remainder::ByASum => b.binary_at(SMALL, Binary::Add, divisor, index),
        _ => divisor,
    };
    let mut digit = b.binary(Binary::Mod, past, by);
    if let Remainder::Neighbors(offset) = like {
        let offset = b.constant(SMALL, offset);
        let adjacent = b.binary_at(SMALL, Binary::Add, offset, index);
        let other = b.binary(Binary::Mod, adjacent, by);
        digit = b.binary(Binary::Add, digit, other);
    } else if !matches!(
        like,
        Remainder::Stepped | Remainder::ByTwos | Remainder::ByTheCount
    ) {
        let quotient = b.binary(Binary::Div, past, by);
        digit = b.binary(Binary::Add, digit, quotient);
    }
    let digit = b.convert(Class::Word, digit);
    let ten = b.constant(Class::Word, 10);
    let before = b.binary(Binary::Mul, digits, ten);
    let digits = b.binary(Binary::Add, before, digit);
    b.continue_(&[next, digits]);
}

/// A loop with the form `like`, with `rounds` rounds and this `divisor`.
fn remainders(rounds: u64, divisor: u64, like: Remainder) -> Program {
    let (mut p, main) = Program::new("main");
    let asked = [("rounds", rounds), ("divisor", divisor)].map(|(name, value)| {
        let function = p.declare(name, &[], &[SMALL]);
        p.define(function, |b, _| {
            let value = b.constant(SMALL, value);
            b.ret(&[value]);
        });
        function
    });
    p.define(main, |b, _| {
        let rounds = b.call_one(asked[0], &[]);
        let divisor = b.call_one(asked[1], &[]);
        let first = b.constant(SMALL, 0);
        let none = b.constant(Class::Word, 0);
        let digits = b.loop_(&[first, none], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], rounds);
            let answered = b.if_(
                done,
                &[Class::Word],
                |b| b.yield_(&[state[1]]),
                |b| remaining(b, state, divisor, like),
            );
            b.break_(&answered);
        });
        b.ret(&digits);
    });
    validate(&p).unwrap();
    p
}

/// A remainder by zero is the dividend. The steps have to count up in that
/// case.
#[test]
fn carries_the_remainder_of_a_count_and_steps_it_each_round() {
    for divisor in [0, 1, 2, 3, 5, 9] {
        for rounds in [0, 1, 2, 7] {
            let p = remainders(rounds, divisor, Remainder::Stepped);
            let carried = hoist(&p, 64).expect("a remainder each round is one past");
            validate(&carried).unwrap();
            assert_eq!(each_round(&carried, takes_a_remainder), 0);
            assert_eq!(
                returned(&carried, carried.entry()),
                returned(&p, p.entry()),
                "{rounds} rounds by {divisor}"
            );
        }
    }
}

/// If the loop also takes the quotient, another pass handles both.
#[test]
fn leaves_a_remainder_a_step_does_not_reach() {
    for like in [
        Remainder::ByTwos,
        Remainder::ByTheCount,
        Remainder::WithAQuotient,
        Remainder::ByASum,
    ] {
        assert!(hoist(&remainders(6, 4, like), 64).is_none());
    }
}

/// The divisor is computed before the loop. The [`counters`](super::counters)
/// pass can then update the remainder and the quotient in each round without
/// dividing.
#[test]
fn hoists_what_a_count_is_divided_by() {
    for (rounds, divisor) in [(0, 4), (7, 1), (7, 4), (7, 9)] {
        let mut p = remainders(rounds, divisor, Remainder::ByOneLess);
        p.bind_layout(Layout { word_bits: 64 }).unwrap();
        let hoisted = hoist(&p, 64).expect("a divisor alike every round");
        validate(&hoisted).unwrap();
        let carried = super::counters(&hoisted);
        validate(&carried).unwrap();
        assert_eq!(divided_each_round(&carried), 0);
        assert_eq!(each_round(&carried, takes_a_remainder), 0);
        assert_eq!(returned(&carried, carried.entry()), returned(&p, p.entry()));
    }
}

/// The loop would keep the remainder in one word, and a 16-bit word is too
/// small.
#[test]
fn leaves_a_remainder_wider_than_a_word() {
    assert!(hoist(&remainders(6, 4, Remainder::Stepped), 16).is_none());
}

/// The arm that leaves the loop runs at most once, so its empty list doesn't
/// prevent the move.
#[test]
fn hoists_past_a_test_that_leaves_with_an_empty_list() {
    use super::test_support::{BUFFERS, program};
    for rounds in [0_u64, 3] {
        let (mut p, main) = program("main");
        let asked = p.declare("asked", &[Class::Word], &[Class::Word]);
        p.define(asked, |b, params| b.ret(&[params[0]]));
        p.define(main, |b, _| {
            let shape = b.shape(&[Class::Word]);
            let [zero, one, by, number, rounds] =
                [0, 1, 7, 100, rounds].map(|value| b.constant(Class::Word, value));
            let [by, number, rounds] = [by, number, rounds].map(|n| b.call_one(asked, &[n]));
            let classes = [Class::Word, Class::Buffer(BUFFERS)];
            let answered = b.loop_(&[zero, zero], &classes, |b, state| {
                let done = b.compare(Relation::Equal, state[0], rounds);
                b.if_(
                    done,
                    &[],
                    |b| {
                        let empty = b.buffer_empty(BUFFERS, shape);
                        b.break_(&[state[1], empty]);
                    },
                    |b| {
                        let quotient = b.binary(Binary::Div, number, by);
                        let sum = b.binary(Binary::Add, state[1], quotient);
                        let next = b.binary(Binary::Add, state[0], one);
                        b.continue_(&[next, sum]);
                    },
                );
            });
            b.ret(&answered[..1]);
        });
        validate(&p).unwrap();
        let hoisted = hoist(&p, 64).expect("a quotient alike every round");
        validate(&hoisted).unwrap();
        assert_eq!(divided_each_round(&hoisted), 0);
        assert_eq!(returned(&hoisted, hoisted.entry()), returned(&p, p.entry()));
    }
}

#[test]
fn consecutive_remainders_need_only_one_update() {
    for (offset, updates) in [(2, 1), (4, 1), (5, 2)] {
        for divisor in [0, 1, 3, 7] {
            let p = remainders(7, divisor, Remainder::Neighbors(offset));
            let held = hoist(&p, 64).unwrap();
            validate(&held).unwrap();
            assert_eq!(returned(&held, held.entry()), returned(&p, p.entry()));
            assert_eq!(each_round(&held, takes_a_remainder), 0);
            // One loop exit test plus one wrap test per independent update.
            assert_eq!(
                each_round(&held, |op| matches!(op, Op::If { .. })),
                1 + updates
            );
        }
    }
}
