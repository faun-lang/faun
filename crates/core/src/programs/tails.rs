//! Functions calling each other in tail position, `steps` times.
//!
//! A test makes `steps` more than its target's stack has frames for. Each
//! program exits with a number below 97, which [`all`] gives.

use crate::ir::Class::Word;
use crate::ir::{Binary, Builder, FunctionId, Program, Relation, ValueId};

fn word(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Word, value)
}

/// `(total + added) % 97`, so that no total outgrows a 16-bit word.
fn added(b: &mut Builder, total: ValueId, added: u64) -> ValueId {
    let added = word(b, added);
    let sum = b.binary(Binary::Add, total, added);
    let modulus = word(b, 97);
    b.binary(Binary::Mod, sum, modulus)
}

/// Where `n` is zero, what `done` makes; otherwise what `going` makes of
/// `n - 1`, which is the call in tail position.
fn counted(
    b: &mut Builder,
    n: ValueId,
    results: usize,
    done: impl FnOnce(&mut Builder) -> Vec<ValueId>,
    going: impl FnOnce(&mut Builder, ValueId) -> Vec<ValueId>,
) -> Vec<ValueId> {
    let zero = word(b, 0);
    let ended = b.compare(Relation::Equal, n, zero);
    b.if_(
        ended,
        &vec![Word; results],
        |b| {
            let values = done(b);
            b.yield_(&values);
        },
        |b| {
            let one = word(b, 1);
            let less = b.binary(Binary::Sub, n, one);
            let values = going(b, less);
            b.yield_(&values);
        },
    )
}

/// `down(n, total)` and `across(n, total)` count `n` down by turns, each
/// adding to the total and handing it to the other.
#[must_use]
pub fn counts_by_turns(steps: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let down = program.declare("down", &[Word, Word], &[Word]);
    let across = program.declare("across", &[Word, Word], &[Word]);
    for (function, other, step) in [(down, across, 1), (across, down, 2)] {
        program.define(function, |b, args| {
            let total = counted(
                b,
                args[0],
                1,
                |_| vec![args[1]],
                |b, less| {
                    let next = added(b, args[1], step);
                    b.call(other, &[less, next])
                },
            );
            b.ret(&total);
        });
    }
    program.define(main, |b, _| {
        let steps = word(b, steps);
        let zero = word(b, 0);
        let total = b.call_one(down, &[steps, zero]);
        b.ret(&[total]);
    });
    program
}

/// `wide` takes ten words and `narrow` five, more than any target passes
/// in registers, and both return seven, more than any returns in them:
/// each hands the other its words turned round.
#[must_use]
pub fn passes_many_by_turns(steps: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let wide = program.declare("wide", &[Word; 10], &[Word; 7]);
    let narrow = program.declare("narrow", &[Word; 5], &[Word; 7]);
    define_wide(&mut program, wide, narrow);
    program.define(narrow, |b, args| {
        let words = counted(
            b,
            args[0],
            7,
            |_| {
                vec![
                    args[1], args[2], args[3], args[4], args[1], args[2], args[3],
                ]
            },
            |b, less| {
                let first = added(b, args[1], 1);
                let passed = [
                    less, args[2], args[3], args[4], first, args[1], args[2], args[3], args[4],
                    first,
                ];
                b.call(wide, &passed)
            },
        );
        b.ret(&words);
    });
    program.define(main, |b, _| {
        let steps = word(b, steps);
        let words: Vec<_> = (1..=9).map(|at| word(b, at)).collect();
        let passed: Vec<_> = std::iter::once(steps).chain(words).collect();
        let returned = b.call(wide, &passed);
        let total = weighed(b, &returned);
        b.ret(&[total]);
    });
    program
}

/// The sum of each of `words` times its place, counted from one, mod 97.
fn weighed(b: &mut Builder, words: &[ValueId]) -> ValueId {
    let mut total = word(b, 0);
    for (at, &value) in (1..).zip(words) {
        let factor = word(b, at);
        let weighed = b.binary(Binary::Mul, value, factor);
        total = b.binary(Binary::Add, total, weighed);
    }
    let modulus = word(b, 97);
    b.binary(Binary::Mod, total, modulus)
}

fn define_wide(program: &mut Program, wide: FunctionId, narrow: FunctionId) {
    program.define(wide, |b, args| {
        let words = counted(
            b,
            args[0],
            7,
            |_| args[1..8].to_vec(),
            |b, less| {
                let last = added(b, args[9], 3);
                b.call(narrow, &[less, last, args[8], args[7], args[6]])
            },
        );
        b.ret(&words);
    });
}

/// Every program here, at `steps`, with the status it exits with.
#[must_use]
pub fn all(steps: u64) -> [(&'static str, Program, u64); 2] {
    [
        (
            "counts by turns",
            counts_by_turns(steps),
            counted_by_turns(steps),
        ),
        (
            "passes many by turns",
            passes_many_by_turns(steps),
            passed_by_turns(steps),
        ),
    ]
}

fn counted_by_turns(steps: u64) -> u64 {
    (0..steps).fold(0, |total, step| (total + 1 + step % 2) % 97)
}

fn passed_by_turns(steps: u64) -> u64 {
    let mut words: Vec<u64> = (1..=9).collect();
    for _ in 0..steps {
        words = if words.len() == 9 {
            vec![(words[8] + 3) % 97, words[7], words[6], words[5]]
        } else {
            let first = (words[0] + 1) % 97;
            vec![
                words[1], words[2], words[3], first, words[0], words[1], words[2], words[3], first,
            ]
        };
    }
    let returned: Vec<u64> = if words.len() == 9 {
        words[..7].to_vec()
    } else {
        [&words[..4], &words[..3]].concat()
    };
    (1..)
        .zip(returned)
        .map(|(at, value)| at * value)
        .sum::<u64>()
        % 97
}
