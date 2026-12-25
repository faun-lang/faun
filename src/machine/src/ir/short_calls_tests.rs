use super::test_support::returned;
use super::{
    Binary, Builder, Class, FunctionId, Op, Program, Relation, ValueId, short_calls::short_calls,
    validate,
};

/// The way that `found` returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Leaves {
    /// From the loop that it ends in.
    Within,
    /// From a branch after the loop, on the loop's result.
    Past,
    /// From a loop that has more code after it.
    Early,
    /// Like `Within`, after a call to another short function.
    Calling,
    /// Like `Within`, after a call to a function that calls itself.
    Recursing,
}

/// Writes `found(from)`, the first multiple of five from `from` up.
#[expect(clippy::too_many_lines, reason = "one loop, left in each way")]
fn found(b: &mut Builder, from: ValueId, leaves: Leaves, other: FunctionId) {
    let [zero, one, five] = [0, 1, 5].map(|value| b.constant(Class::Word, value));
    let from = if matches!(leaves, Leaves::Calling | Leaves::Recursing) {
        b.call_one(other, &[from])
    } else {
        from
    };
    let returns = leaves != Leaves::Past;
    let results: &[Class] = if returns && leaves != Leaves::Early {
        &[]
    } else {
        &[Class::Word]
    };
    let last = b.loop_(&[from], results, |b, state| {
        let over = b.binary(Binary::Mod, state[0], five);
        let divides = b.compare(Relation::Equal, over, zero);
        b.if_(
            divides,
            &[],
            |b| {
                if returns {
                    b.ret(&[state[0]]);
                } else {
                    b.break_(&[state[0]]);
                }
            },
            |b| {
                if leaves == Leaves::Early {
                    let first = b.compare(Relation::Equal, state[0], one);
                    b.exit_if(first, |b| b.break_(&[five]));
                }
                let next = b.binary(Binary::Add, state[0], one);
                b.continue_(&[next]);
            },
        );
    });
    match leaves {
        Leaves::Within | Leaves::Calling | Leaves::Recursing => {}
        Leaves::Early => b.ret(&last),
        Leaves::Past => {
            let is_zero = b.compare(Relation::Equal, last[0], zero);
            b.if_(is_zero, &[], |b| b.ret(&[one]), |b| b.ret(&last));
        }
    }
}

/// Returns `value`, or a hundred if it is larger. The hundred comes from a call
/// to `other` if `leaves` is [`Leaves::Recursing`].
fn capped(b: &mut Builder, value: ValueId, leaves: Leaves, other: FunctionId) {
    let hundred = b.constant(Class::Word, 100);
    let over = b.compare(Relation::Less, hundred, value);
    let answer = b.if_(
        over,
        &[Class::Word],
        |b| {
            let answer = if leaves == Leaves::Recursing {
                b.call_one(other, &[hundred])
            } else {
                hundred
            };
            b.yield_(&[answer]);
        },
        |b| b.yield_(&[value]),
    );
    b.ret(&answer);
}

/// A loop over the numbers below ten that adds up the results of `found`. It
/// calls `found` `asked` times in each round, and once before the loop if
/// `outside`.
fn summing(leaves: Leaves, asked: usize, outside: bool) -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    let other = p.declare("other", &[Class::Word], &[Class::Word]);
    p.define(other, |b, params| capped(b, params[0], leaves, other));
    let find = p.declare("found", &[Class::Word], &[Class::Word]);
    p.define(find, |b, params| found(b, params[0], leaves, other));
    p.define(main, |b, _| {
        let [zero, one, ten] = [0, 1, 10].map(|value| b.constant(Class::Word, value));
        let start = if outside {
            b.call_one(find, &[one])
        } else {
            zero
        };
        let answer = b.loop_(&[zero, start], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], ten);
            b.exit_if(done, |b| b.break_(&[state[1]]));
            let sum = (0..asked).fold(state[1], |sum, _| {
                let found = b.call_one(find, &[state[0]]);
                b.binary(Binary::Add, sum, found)
            });
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next, sum]);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    (p, find)
}

fn calls(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter(|op| matches!(op, Op::Call { .. }))
        .count()
}

/// If only the loop calls the function, pruning removes it after it is inlined.
/// If it is also called elsewhere, it stays and is still called there.
#[test]
fn writes_out_a_short_function_a_loop_calls() {
    for leaves in [Leaves::Within, Leaves::Past, Leaves::Calling] {
        for outside in [false, true] {
            let (p, find) = summing(leaves, 2, outside);
            let written = short_calls(&p).expect("a short function");
            let written = super::prune::prune(written);
            validate(&written).unwrap();
            assert_eq!(calls(&written), usize::from(outside), "{leaves:?}");
            assert_eq!(written.function(find).body().is_some(), outside);
            assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
        }
    }
}

#[test]
fn keeps_a_call_it_cannot_write_out() {
    for leaves in [Leaves::Early, Leaves::Recursing] {
        let (p, _) = summing(leaves, 1, false);
        assert!(short_calls(&p).is_none(), "{leaves:?}");
    }
}

/// Too many copies aren't worth it, and a call outside a loop runs only once.
#[test]
fn keeps_calls_whose_copies_add_too_much() {
    assert!(short_calls(&summing(Leaves::Within, 10, false).0).is_some());
    assert!(short_calls(&summing(Leaves::Within, 60, false).0).is_none());
    assert!(short_calls(&summing(Leaves::Within, 0, true).0).is_none());
}

/// A function `last` with a loop that calls `found` in its last round. `main`
/// calls `last` once, or in each round of a loop if `each_round`.
fn asking_last(each_round: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let find = p.declare("found", &[Class::Word], &[Class::Word]);
    p.define(find, |b, params| found(b, params[0], Leaves::Within, find));
    let last = p.declare("last", &[Class::Word], &[Class::Word]);
    p.define(last, |b, params| {
        let [one, ten] = [1, 10].map(|value| b.constant(Class::Word, value));
        b.loop_(&[params[0]], &[], |b, state| {
            let over = b.compare(Relation::Less, ten, state[0]);
            b.exit_if(over, |b| {
                let answer = b.call_one(find, &[state[0]]);
                b.ret(&[answer]);
            });
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next]);
        });
    });
    p.define(main, |b, _| {
        let [zero, one, five] = [0, 1, 5].map(|value| b.constant(Class::Word, value));
        let answer = b.loop_(&[zero, zero], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], five);
            let found = if each_round { state[1] } else { zero };
            let ask = |b: &mut Builder| b.call_one(last, &[found]);
            let found = if each_round { ask(b) } else { found };
            b.exit_if(done, |b| {
                let answer = if each_round { found } else { ask(b) };
                b.break_(&[answer]);
            });
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next, found]);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

/// A call on the way out of a loop runs once, unless its function is itself
/// called in a loop.
#[test]
fn keeps_a_call_made_on_the_way_out_of_a_loop() {
    assert!(short_calls(&asking_last(false)).is_none());
    let p = asking_last(true);
    let written = short_calls(&p).expect("a call made each round");
    validate(&written).unwrap();
    assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
}

/// A call to a function that never returns stands in the middle of its
/// caller, which the loop written out there would end.
#[test]
fn keeps_a_call_that_never_returns() {
    let (mut p, main) = Program::new("main");
    let forever = p.declare("forever", &[Class::Word], &[Class::Word]);
    p.define(forever, |b, params| {
        b.loop_(&[params[0]], &[], |b, state| b.continue_(&[state[0]]));
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let answer = b.loop_(&[zero], &[Class::Word], |b, state| {
            let answered = b.call_one(forever, &[state[0]]);
            let done = b.compare(Relation::Equal, answered, zero);
            b.exit_if(done, |b| b.break_(&[answered]));
            b.continue_(&[answered]);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    assert!(short_calls(&p).is_none());
}
