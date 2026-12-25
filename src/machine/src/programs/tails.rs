//! Functions that call each other in tail position, `steps` times.
//!
//! A test chooses more `steps` than the target's stack has room for. Each
//! program exits with a status below 97, which [`all`] lists.

use crate::ir::Class::{self, Word};
use crate::ir::{Binary, Builder, FunctionId, Offset, Program, Relation, ValueId, Width};

fn word(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Word, value)
}

/// Computes `(total + added) % 97`, which always fits in a 16-bit word.
fn added(b: &mut Builder, total: ValueId, added: u64) -> ValueId {
    let added = word(b, added);
    let sum = b.binary(Binary::Add, total, added);
    let modulus = word(b, 97);
    b.binary(Binary::Mod, sum, modulus)
}

/// Returns the values of `done` if `n` is zero, and otherwise those of
/// `going(n - 1)`, which makes the tail call.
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

/// `down(n, total)` and `across(n, total)` call each other with `n - 1` and a
/// larger total.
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

/// Two functions that count down by calling each other, each time with a new
/// box.
///
/// `boxing(n, box)` and `unboxing(n, box)` read the total from their box. The
/// caller owns the box that it builds, and passes its claim on with it.
///
/// One kind of box stores the total once and the other twice. A function can
/// therefore never reuse the box it is passed for the one it builds, which
/// would make it own the box in any case.
#[must_use]
pub fn passes_boxes_by_turns(steps: u64) -> Program {
    let (mut program, main) = super::program("main");
    let boxed = Class::Cell(super::CELLS);
    let boxing = program.declare("boxing", &[Word, boxed], &[Word]);
    let unboxing = program.declare("unboxing", &[Word, boxed], &[Word]);
    for (function, other, step, words) in [(boxing, unboxing, 1, 1), (unboxing, boxing, 2, 2)] {
        program.define(function, |b, args| {
            let given = b.shape(&vec![Word; words]);
            let built = b.shape(&vec![Word; 3 - words]);
            let total = b.cell_field(Word, given, args[1], 0);
            let total = counted(
                b,
                args[0],
                1,
                |_| vec![total],
                |b, less| {
                    let next = added(b, total, step);
                    let next = b.cell(super::CELLS, 0, built, &vec![next; 3 - words]);
                    b.call(other, &[less, next])
                },
            );
            b.ret(&total);
        });
    }
    program.define(main, |b, _| {
        let one = b.shape(&[Word]);
        let steps = word(b, steps);
        let zero = word(b, 0);
        let first = b.cell(super::CELLS, 0, one, &[zero]);
        let total = b.call_one(boxing, &[steps, first]);
        b.ret(&[total]);
    });
    program
}

/// `wide` takes ten words and `narrow` five, which is more than any target
/// passes in registers. Both return seven, which is more than any target
/// returns in registers.
///
/// They call each other with the words in a different order.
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

/// Computes the sum of each word times its position, counted from one, modulo
/// 97.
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

/// Tests that a call clobbers the registers of the function that the callee
/// tail-calls.
///
/// The entry keeps twelve words across a call of `passing`. That function only
/// tail-calls `busy`, which needs twelve words of its own at once.
#[must_use]
pub fn keeps_words_across_a_call_that_becomes_another(steps: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let busy = program.declare("busy", &[Word], &[Word]);
    let passing = program.declare("passing", &[Word], &[Word]);
    program.define(busy, |b, args| {
        let words: Vec<_> = (1..=12).map(|at| added(b, args[0], at)).collect();
        let products: Vec<_> = words
            .iter()
            .zip(words.iter().rev())
            .map(|(&left, &right)| b.binary(Binary::Mul, left, right))
            .collect();
        let total = weighed(b, &products);
        b.ret(&[total]);
    });
    program.define(passing, |b, args| {
        let result = b.call(busy, args);
        b.ret(&result);
    });
    // Read from a global, so that the words the entry keeps aren't constants.
    let start = program.global(&(steps % 97).to_le_bytes());
    program.define(main, |b, _| {
        let at = b.address_of(start);
        let steps = b.load(Width::Word, at, Offset::Words(0));
        let kept: Vec<_> = (20..32).map(|at| added(b, steps, at)).collect();
        let from_busy = b.call_one(passing, &[steps]);
        let total = weighed(b, &[kept, vec![from_busy]].concat());
        b.ret(&[total]);
    });
    program
}

fn kept_across_a_call(steps: u64) -> u64 {
    let start = steps % 97;
    let words: Vec<u64> = (1..=12).map(|at| (start + at) % 97).collect();
    let products: Vec<u64> = words
        .iter()
        .zip(words.iter().rev())
        .map(|(l, r)| l * r)
        .collect();
    let busy = weigh(&products);
    let kept: Vec<u64> = (20..32).map(|at| (start + at) % 97).collect();
    weigh(&[kept, vec![busy]].concat())
}

fn weigh(words: &[u64]) -> u64 {
    (1..).zip(words).map(|(at, value)| at * value).sum::<u64>() % 97
}

/// Returns every program of this module, with its name and its exit status.
#[must_use]
pub fn all(steps: u64) -> [(&'static str, Program, u64); 4] {
    [
        (
            "counts by turns",
            counts_by_turns(steps),
            counted_by_turns(steps),
        ),
        (
            "passes boxes by turns",
            passes_boxes_by_turns(steps),
            counted_by_turns(steps),
        ),
        (
            "passes many by turns",
            passes_many_by_turns(steps),
            passed_by_turns(steps),
        ),
        (
            "keeps words across a call that becomes another",
            keeps_words_across_a_call_that_becomes_another(steps),
            kept_across_a_call(steps),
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
    weigh(&returned)
}
