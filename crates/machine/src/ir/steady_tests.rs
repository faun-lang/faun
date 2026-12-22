use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, steady, validate};

/// How many parameters each loop of the entry carries, outermost first.
fn carried(p: &Program) -> Vec<usize> {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter_map(|op| match *op {
            Op::Loop { initial, .. } => Some(initial.len()),
            _ => None,
        })
        .collect()
}

/// Rounds of an outer loop, each summing a step `k` five times in an inner
/// loop: both hand `k` on as it came, and the outer hands the inner its own
/// `k`, so once the inner's goes the outer's can.
fn nested() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let k = b.constant(Class::Word, 7);
        let result = b.loop_(&[zero, zero, k], &[Class::Word], |b, outer| {
            let (round, total, k) = (outer[0], outer[1], outer[2]);
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, round, three);
            b.exit_if(done, |b| b.break_(&[total]));
            let summed = b.loop_(&[zero, total, k], &[Class::Word], |b, inner| {
                let (count, sum, k) = (inner[0], inner[1], inner[2]);
                let five = b.constant(Class::Word, 5);
                let done = b.compare(Relation::Equal, count, five);
                b.exit_if(done, |b| b.break_(&[sum]));
                let one = b.constant(Class::Word, 1);
                let next = b.binary(Binary::Add, count, one);
                let sum = b.binary(Binary::Add, sum, k);
                b.continue_(&[next, sum, k]);
            });
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, round, one);
            b.continue_(&[next, summed[0], k]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn reads_invariant_loop_state_from_entry() {
    let source = nested();
    validate(&source).unwrap();
    assert_eq!(carried(&source), [3, 3]);
    let value = steady(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [2, 2]);
    assert_eq!(returned(&value, value.entry()), [105u8.into()]);
}

fn forwarded_state(changes: bool) -> Program {
    let (mut program, main) = Program::new("main");
    program
        .bind_layout(super::Layout { word_bits: 64 })
        .unwrap();
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let result = b.loop_(&[zero, two], &[Class::Word], |b, now| {
            let [step, state] = [now[0], now[1]];
            let finished = b.compare(Relation::Equal, step, two);
            b.exit_if(finished, |b| b.break_(&[state]));
            let first = b.compare(Relation::Equal, step, zero);
            let next = b.if_(
                first,
                &[Class::Word],
                |b| b.yield_(&[state]),
                |b| b.yield_(&[if changes { one } else { state }]),
            );
            let step = b.binary(Binary::Add, step, one);
            b.continue_(&[step, next[0]]);
        });
        b.ret(&result);
    });
    program
}

#[test]
fn both_branches_must_forward_the_same_loop_state() {
    for changes in [false, true] {
        let source = forwarded_state(changes);
        let value = steady(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [if changes { 2 } else { 1 }]);
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry())
        );
    }
}

#[test]
fn only_constants_repeated_on_every_back_edge_leave_the_loop() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let tag = b.constant(Class::Word, 7);
        let result = b.loop_(&[zero, tag, tag], &[Class::Word], |b, now| {
            let [count, fixed, changing] = [now[0], now[1], now[2]];
            let two = b.constant(Class::Word, 2);
            let done = b.compare(Relation::Equal, count, two);
            b.exit_if(done, |b| {
                let sum = b.binary(Binary::Add, fixed, changing);
                b.break_(&[sum]);
            });
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, count, one);
            let first = b.compare(Relation::Equal, count, zero);
            b.exit_if(first, |b| {
                let seven = b.constant(Class::Word, 7);
                b.continue_(&[next, seven, seven]);
            });
            let eight = b.constant(Class::Word, 8);
            b.continue_(&[next, fixed, eight]);
        });
        b.ret(&result);
    });
    let rewritten = steady(&p);
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), [2]);
    assert_eq!(returned(&rewritten, main), [15u8.into()]);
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
    let rewritten = steady(&p);
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), [1]);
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
    let rewritten = steady(&counted_down(false));
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), [1]);
    assert_eq!(returned(&rewritten, rewritten.entry()), [4u8.into()]);
}

#[test]
fn keeps_a_count_the_loop_tests() {
    let rewritten = steady(&counted_down(true));
    validate(&rewritten).unwrap();
    assert_eq!(carried(&rewritten), [2]);
    assert_eq!(returned(&rewritten, rewritten.entry()), [4u8.into()]);
}

/// A loop counting twice, the second count started at `start` and stepped
/// by `step`, that sums the products of the two.
fn counted_twice(start: u64, step: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let start = b.constant(Class::Word, start);
        let result = b.loop_(&[zero, start, zero], &[Class::Word], |b, now| {
            let [first, second, sum] = [now[0], now[1], now[2]];
            let four = b.constant(Class::Word, 4);
            let done = b.compare(Relation::Equal, first, four);
            b.exit_if(done, |b| b.break_(&[sum]));
            let product = b.binary(Binary::Mul, first, second);
            let sum = b.binary(Binary::Add, sum, product);
            let one = b.constant(Class::Word, 1);
            let first = b.binary(Binary::Add, first, one);
            let step = b.constant(Class::Word, step);
            let second = b.binary(Binary::Add, second, step);
            b.continue_(&[first, second, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn keeps_one_of_two_counts_that_start_and_step_alike() {
    for (start, step, kept, sum) in [(0, 1, 2, 14u8), (1, 1, 3, 20), (0, 2, 3, 28)] {
        let source = counted_twice(start, step);
        let value = steady(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [kept]);
        assert_eq!(returned(&value, value.entry()), [sum.into()]);
    }
}

/// Two rounds, each adding what an inner loop returns: 7 where its test
/// holds, and `other` or 7 where it does not.
fn adding_inner_results(other: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[zero, zero], &[Class::Word], |b, now| {
            let [count, sum] = [now[0], now[1]];
            let two = b.constant(Class::Word, 2);
            let done = b.compare(Relation::Equal, count, two);
            b.exit_if(done, |b| b.break_(&[sum]));
            let inner = b.loop_(&[count], &[Class::Word], |b, state| {
                let test = b.compare(Relation::Equal, state[0], zero);
                let chosen = b.if_(
                    test,
                    &[Class::Word],
                    |b| {
                        let seven = b.constant(Class::Word, 7);
                        b.yield_(&[seven]);
                    },
                    |b| {
                        let other = b.constant(Class::Word, other);
                        b.yield_(&[other]);
                    },
                );
                b.break_(&chosen);
            })[0];
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, count, one);
            let sum = b.binary(Binary::Add, sum, inner);
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn reads_a_result_that_is_one_constant_every_way() {
    let added = |p: &Program| {
        let reads = |value| p.constant_value(value).is_some_and(|number| number == 7);
        p.ops
            .iter()
            .filter(|op| {
                matches!(op, Op::Binary { op: Binary::Add, left, right }
                    if reads(*left) || reads(*right))
            })
            .count()
    };
    for (other, constant) in [(7, 1), (8, 0)] {
        let p = adding_inner_results(other);
        let rewritten = super::steady_if_needed(&p).unwrap_or_else(|| p.clone());
        validate(&rewritten).unwrap();
        assert_eq!(added(&rewritten), constant, "{other}");
        assert_eq!(
            returned(&rewritten, rewritten.entry()),
            returned(&p, p.entry())
        );
    }
}
