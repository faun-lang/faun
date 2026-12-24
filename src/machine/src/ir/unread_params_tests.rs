use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, unread_params::unread_params, validate};

/// A loop counting down from 4 with a second value it only passes round,
/// answering the count or, where `answers_passed`, the value passed.
fn counting(answers_passed: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let four = b.constant(Class::Word, 4);
        let seven = b.constant(Class::Word, 7);
        let answer = b.loop_(&[four, seven], &[Class::Word], |b, state| {
            let [left, passed] = [state[0], state[1]];
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, left, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[if answers_passed { passed } else { left }]),
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let less = b.binary(Binary::Sub, left, one);
                    b.continue_(&[less, passed]);
                },
            );
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

/// How many values the loops in `p`'s entry carry round.
fn carried(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter_map(|op| match op {
            &Op::Loop { body, .. } => Some(p.values(p.region(body).params).len()),
            _ => None,
        })
        .sum()
}

/// What a loop only passes round goes.
#[test]
fn takes_out_what_a_loop_only_passes_round() {
    let p = counting(false);
    let cut = unread_params(&p).expect("the loop only passes its second value");
    validate(&cut).unwrap();
    assert_eq!(carried(&p), 2);
    assert_eq!(carried(&cut), 1);
    assert_eq!(returned(&cut, cut.entry()), returned(&p, p.entry()));
}

/// What a loop answers stays.
#[test]
fn keeps_what_a_loop_reads() {
    assert!(unread_params(&counting(true)).is_none());
}
