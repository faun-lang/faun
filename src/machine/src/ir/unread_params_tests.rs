use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, unread_params::unread_params, validate};

/// A loop that counts down from 4 and passes a second value on unchanged. It
/// returns the count, or the second value if `answers_passed`.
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

fn carried(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter_map(|op| match op {
            &Op::Loop { body, .. } => Some(p.values(p.region(body).params).len()),
            _ => None,
        })
        .sum()
}

#[test]
fn takes_out_what_a_loop_only_passes_round() {
    let p = counting(false);
    let mut cut = p.clone();
    assert!(unread_params(&mut cut));
    assert_eq!(cut.results, p.results);
    validate(&cut).unwrap();
    assert_eq!(carried(&p), 2);
    assert_eq!(carried(&cut), 1);
    assert_eq!(returned(&cut, cut.entry()), returned(&p, p.entry()));
}

#[test]
fn keeps_what_a_loop_reads() {
    assert!(!unread_params(&mut counting(true)));
}

#[test]
fn follows_permuted_tail_arguments_without_renumbering_survivors() {
    let (mut p, main) = Program::new("main");
    let outer = p.declare("outer", &[Class::Word; 2], &[Class::Word]);
    let inner = p.declare("inner", &[Class::Word; 2], &[Class::Word]);
    p.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let answer = b.call_one(outer, &[one, two]);
        b.ret(&[answer]);
    });
    p.define(outer, |b, args| b.tail_call(inner, &[args[1], args[0]]));
    p.define(inner, |b, args| b.ret(&args[..1]));

    let first = p.function(outer).body().unwrap();
    let second = p.function(inner).body().unwrap();
    let keep = [p.params(first)[1], p.params(second)[0]];
    let answer = returned(&p, main);
    assert!(unread_params(&mut p));
    validate(&p).unwrap();
    assert_eq!(p.params(first), &keep[0..1]);
    assert_eq!(p.params(second), &keep[1..]);
    assert!(!unread_params(&mut p));
    super::drop_unwritten(&mut p);
    validate(&p).unwrap();
    assert_eq!(returned(&p, main), answer);
}
