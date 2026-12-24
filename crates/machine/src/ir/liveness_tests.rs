use super::test_support::returned;
use super::{Binary, Class, FunctionId, Op, Program, Relation, prune, validate};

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
    let cut = prune(p.clone());
    validate(&cut).unwrap();
    assert_eq!(carried(&p), 2);
    assert_eq!(carried(&cut), 1);
    assert_eq!(returned(&cut, cut.entry()), returned(&p, p.entry()));
}

/// What a loop answers stays.
#[test]
fn keeps_what_a_loop_reads() {
    assert_eq!(carried(&prune(counting(true))), 2);
}

#[test]
fn drops_a_changing_parameter_only_when_the_body_never_reads_it() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let result = b.loop_(&[zero, zero], &[Class::Word], |b, now| {
            let done = b.compare(Relation::Equal, now[0], one);
            b.exit_if(done, |b| b.break_(&[now[0]]));
            b.continue_(&[one, one]);
        });
        b.ret(&result);
    });
    let rewritten = prune(p);
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), 1);
    assert_eq!(returned(&rewritten, main), [1u8.into()]);
}

/// An index counting up to four, and beside it a count going down from
/// nine that only the exit test reads if `tested`, or else only the step
/// making its next value.
fn counted_down(tested: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let nine = b.constant(Class::Word, 9);
        let result = b.loop_(&[zero, nine], &[Class::Word], |b, now| {
            let [index, count] = [now[0], now[1]];
            let four = b.constant(Class::Word, 4);
            let watched = if tested { count } else { index };
            let limit = if tested {
                b.constant(Class::Word, 5)
            } else {
                four
            };
            let done = b.compare(Relation::Equal, watched, limit);
            b.exit_if(done, |b| b.break_(&[index]));
            let one = b.constant(Class::Word, 1);
            let index = b.binary(Binary::Add, index, one);
            let count = b.binary(Binary::Sub, count, one);
            b.continue_(&[index, count]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn drops_a_count_read_only_by_its_own_step() {
    let rewritten = prune(counted_down(false));
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), 1);
    assert_eq!(returned(&rewritten, rewritten.entry()), [4u8.into()]);
}

#[test]
fn keeps_a_count_the_loop_tests() {
    let rewritten = prune(counted_down(true));
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), 2);
    assert_eq!(returned(&rewritten, rewritten.entry()), [4u8.into()]);
}

/// A function counting its first parameter down by calling itself, with a
/// second it passes on and, where `answers_passed`, returns.
fn recursion(answers_passed: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let word = [Class::Word];
    let count = p.declare("count", &[Class::Word; 2], &word);
    p.define(count, |b, params| {
        let [left, passed] = [params[0], params[1]];
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, left, zero);
        b.exit_if(done, |b| {
            b.ret(&[if answers_passed { passed } else { left }])
        });
        let one = b.constant(Class::Word, 1);
        let less = b.binary(Binary::Sub, left, one);
        let two = b.constant(Class::Word, 2);
        let more = b.binary(Binary::Add, passed, two);
        let answer = b.call(count, &[less, more]);
        b.ret(&answer);
    });
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let answer = b.call(count, &[three, three]);
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn takes_out_what_a_function_passes_only_to_itself() {
    for (answers_passed, params, answer) in [(false, 1, 0u8), (true, 2, 9)] {
        let p = recursion(answers_passed);
        let cut = prune(p.clone());
        validate(&cut).unwrap();
        let taken = |p: &Program| p.functions().iter().map(|f| f.params.len()).sum::<usize>();
        assert_eq!((taken(&p), taken(&cut)), (2, params));
        assert_eq!(returned(&cut, cut.entry()), [answer.into()]);
    }
}

/// `main` calls `shared` alone, or with `other_called` also `other`, which is
/// passed what it returns and calls `shared` too.
fn calling(other_called: bool) -> (Program, [FunctionId; 2]) {
    let (mut p, main) = Program::new("main");
    let [shared, other] =
        ["shared", "other"].map(|name| p.declare(name, &[Class::Word; 2], &[Class::Word]));
    p.define(shared, |b, params| b.ret(&params[..1]));
    p.define(other, |b, params| {
        let answer = b.call(shared, &[params[1], params[0]]);
        b.ret(&answer);
    });
    p.define(main, |b, _| {
        let [seven, nine] = [7, 9].map(|number| b.constant(Class::Word, number));
        let mut answer = b.call(shared, &[seven, nine]);
        if other_called {
            answer = b.call(other, &[nine, answer[0]]);
        }
        b.ret(&answer);
    });
    validate(&p).unwrap();
    (p, [shared, other])
}

/// A function nothing calls goes, and with it what only it reads.
#[test]
fn takes_out_a_function_nothing_calls() {
    for other_called in [false, true] {
        let (p, functions) = calling(other_called);
        let cut = prune(p.clone());
        validate(&cut).unwrap();
        let taken = functions.map(|id| {
            let function = cut.function(id);
            function
                .body()
                .map(|_| cut.signature(function.params).len())
        });
        let expected = if other_called { Some(1) } else { None };
        assert_eq!(taken, [Some(1), expected]);
        assert_eq!(returned(&cut, cut.entry()), returned(&p, p.entry()));
    }
}
