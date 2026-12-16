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
fn branch_forwarding_alone_keeps_the_loop_state() {
    for changes in [false, true] {
        let source = forwarded_state(changes);
        let value = steady(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [2]);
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

fn repeated_step(trips: u64, live: bool, shift: u16) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(super::Layout { word_bits: 64 }).unwrap();
    p.define(main, |b, _| {
        let ty = Class::fixed(64);
        let zero = b.constant(Class::Word, 0);
        let n = b.constant(Class::Word, trips);
        let seed = b.constant(ty, 31);
        let total = b.constant(ty, 0);
        let result = b.loop_(&[n, seed, total], &[ty], |b, args| {
            let done = b.compare(Relation::Equal, args[0], zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[args[2]]),
                |b| {
                    let shifted = b.shift(ty, super::Direction::Up, args[1], 3);
                    let first = b.binary_at(ty, Binary::Xor, args[1], shifted);
                    let shifted = b.shift(ty, super::Direction::Up, first, shift);
                    let second = b.binary_at(ty, Binary::Xor, first, shifted);
                    let term =
                        b.binary_at(ty, Binary::Add, second, if live { args[1] } else { first });
                    let sum = b.binary_at(ty, Binary::Add, args[2], term);
                    let one = b.constant(Class::Word, 1);
                    let next = b.binary(Binary::Sub, args[0], one);
                    b.continue_(&[next, first, sum]);
                },
            );
        });
        b.ret(&result);
    });
    p
}

#[test]
fn advances_only_an_identical_step_that_consumes_the_old_state() {
    for trips in [0, 1, 2, 9, 48] {
        for (live, shift) in [(false, 3), (true, 3), (false, 4)] {
            let p = repeated_step(trips, live, shift);
            validate(&p).unwrap();
            let out = steady(&p);
            validate(&out).unwrap();
            assert_eq!(returned(&p, p.entry()), returned(&out, out.entry()));
            let body = out.function(out.entry()).body().unwrap();
            let advanced = out
                .ops(body)
                .iter()
                .any(|op| matches!(op, Op::Shift { .. }));
            assert_eq!(advanced, !live && shift == 3);
        }
    }
}
