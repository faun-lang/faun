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
fn loop_state_forwarded_by_every_arm_reads_from_entry() {
    for (changes, parameters) in [(false, 1), (true, 2)] {
        let source = forwarded_state(changes);
        let value = steady(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [parameters]);
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry())
        );
    }
}
