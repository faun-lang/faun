use barb::Bounds;

use super::test_support::returned;
use super::{
    Binary, Builder, Class, Layout, Op, Program, Relation, ValueId, hoist::hoist, validate,
};

/// What a loop adding something up each round is like.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Round {
    /// It answers its test where it is done and breaks with the answer, as
    /// lowering writes one, and adds a quotient of two steady numbers.
    Answering,
    /// The arm that is done breaks.
    Breaking,
    /// The round returns what its test answers: the loop is the last of
    /// its function.
    Returning,
    /// The arm that is done is the second.
    DoneSecond,
    /// It answers a second test, of whether the count is past a cap, in
    /// the arm of the first.
    TestedTwice,
    /// It adds a steady number divided three times by this constant.
    ByAConstant(u64),
    /// The quotient is by the count.
    ByTheCount,
    /// A call comes before the quotient.
    AfterACall,
    /// It adds a sum in place of the quotient.
    Summing,
}

/// The numbers a test's loop reads from outside it.
#[derive(Clone, Copy)]
struct Outside {
    rounds: ValueId,
    cap: ValueId,
    number: ValueId,
    asked: super::FunctionId,
}

/// The work of a round: what it adds, added, and the loop gone round.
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

/// A round: the test of whether the loop is done, and the work.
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

/// Leave the loop with what its test `answered`.
fn leave(b: &mut Builder, answered: &[ValueId], round: Round) {
    if round == Round::Returning {
        b.ret(answered);
    } else {
        b.break_(answered);
    }
}

/// The second test of a round, answering the sum and one where the count
/// is past the cap, and the work.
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

/// A loop of `rounds` rounds like `like`, adding up from 1000 and 7.
fn adding(rounds: u64, like: Round) -> Program {
    adding_to(rounds, 1000, like)
}

/// [`adding`], with a cap on the count.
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

/// How many quotients the loops of `p` take in a round.
fn divided_each_round(p: &Program) -> usize {
    each_round(p, divides)
}

/// How many instructions that `count` the loops of `p` hold.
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

/// Where either test is done at once, the loop answers what that test
/// hands on, and nothing is divided.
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

/// A quotient by a power of two is a shift.
#[test]
fn hoists_quotients_by_a_constant_that_each_take_a_product() {
    let p = adding(3, Round::ByAConstant(7));
    let hoisted = hoist(&p, 64).expect("quotients every round takes alike");
    validate(&hoisted).unwrap();
    assert_eq!(divided_each_round(&hoisted), 0);
    assert_eq!(returned(&hoisted, hoisted.entry()), returned(&p, p.entry()));
    assert!(hoist(&adding(3, Round::ByAConstant(8)), 64).is_none());
}

/// A sum held across the loop would take a register for an instruction.
#[test]
fn leaves_what_costs_little() {
    assert!(hoist(&adding(3, Round::Summing), 64).is_none());
}

/// The tests written twice cost a small machine their bytes.
#[test]
fn leaves_the_loops_of_a_small_word() {
    let p = adding(3, Round::Answering);
    assert_eq!(divided_each_round(&super::optimize_lowered(&p, 16)), 1);
    assert_eq!(divided_each_round(&super::optimize_lowered(&p, 64)), 0);
}

/// How a loop takes the remainder of what is three past its count.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Remainder {
    /// By a divisor asked for before the loop, the count going up by one.
    Stepped,
    /// The count goes up by two.
    ByTwos,
    /// By the count after this one.
    ByTheCount,
    /// It takes the quotient too.
    WithAQuotient,
    /// It takes the remainder and the quotient of the count itself, by one
    /// less than the divisor, worked out each round.
    ByOneLess,
    /// The same, by the sum of the divisor and the count.
    ByASum,
}

const SMALL: Class = Class::Bounded(Bounds {
    low: 0,
    high: Some(1 << 20),
});

/// A round of a loop writing out the remainders of what is three past its
/// count, a decimal digit to each.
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
    if !matches!(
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

/// A loop of `rounds` rounds like `like`, taking remainders by `divisor`.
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

/// A divisor of zero leaves what it divides, which the steps count up.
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

/// A quotient beside the remainder is for the pass that carries both.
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

/// A divisor known before the loop lets the loop carry both the remainder
/// and the quotient of its count.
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

/// The loop carries a remainder in a word.
#[test]
fn leaves_a_remainder_wider_than_a_word() {
    assert!(hoist(&remainders(6, 4, Remainder::Stepped), 16).is_none());
}

/// The arm that leaves runs once wherever it is written.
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
