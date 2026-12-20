use super::test_support::returned;
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId, hoist::hoist, validate};

/// What a loop adding something up each round is like.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Round {
    /// It answers its test where it is done and breaks with the answer, as
    /// lowering writes one, and adds a quotient of two steady numbers.
    Answering,
    /// The arm that is done breaks.
    Breaking,
    /// The arm that is done is the second.
    DoneSecond,
    /// It answers a second test, of whether the count is past a cap, in
    /// the arm of the first.
    TestedTwice,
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
            b.break_(&answered);
        }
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
        let sum = b.loop_(&[zero, zero, by], &[Class::Word], |b, state| {
            round(b, state, outside, like);
        });
        b.ret(&sum);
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

/// How many quotients the loops of `p` take in a round.
fn divided_each_round(p: &Program) -> usize {
    p.ops
        .iter()
        .filter_map(|op| match *op {
            Op::Loop { body, .. } => Some(p.every(body).filter(|op| divides(op)).count()),
            _ => None,
        })
        .sum()
}

#[test]
fn hoists_a_quotient_of_steady_numbers_under_the_loops_test() {
    for like in [Round::Answering, Round::Breaking, Round::DoneSecond] {
        for rounds in [0, 1, 3] {
            let p = adding(rounds, like);
            assert_eq!(divided_each_round(&p), 1);
            let hoisted = hoist(&p).expect("a quotient every round takes alike");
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
        let hoisted = hoist(&p).expect("a quotient every round takes alike");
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
    assert!(hoist(&adding(3, Round::ByTheCount)).is_none());
    assert!(hoist(&adding(3, Round::AfterACall)).is_none());
}

/// A sum held across the loop would take a register for an instruction.
#[test]
fn leaves_what_costs_little() {
    assert!(hoist(&adding(3, Round::Summing)).is_none());
}

/// The tests written twice cost a small machine their bytes.
#[test]
fn leaves_the_loops_of_a_small_word() {
    let p = adding(3, Round::Answering);
    assert_eq!(divided_each_round(&super::optimize_lowered(&p, 16)), 1);
    assert_eq!(divided_each_round(&super::optimize_lowered(&p, 64)), 0);
}
