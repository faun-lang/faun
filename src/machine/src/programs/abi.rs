//! Programs whose functions, branches and loops pass many values. Every target
//! must compile them, however few values its calling convention allows. Each
//! returns zero on success.

use barb::float::{Float, Format, Operation};

use crate::ir::{Binary, Builder, Class, FunctionId, Program, Relation, ValueId};

/// A call that checks every argument and result.
///
/// # Panics
/// If a signature is too large to count in a `u64`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture builds both sides of a runtime ABI call"
)]
pub fn function(params: usize, returns: usize) -> Program {
    let (mut program, main) = Program::new("main");
    let function = program.declare(
        "wide",
        &vec![Class::Word; params],
        &vec![Class::Word; returns],
    );
    program.define(function, |b, args| {
        let mut sum = b.constant(Class::Word, 0);
        for &arg in args {
            sum = b.binary(Binary::Add, sum, arg);
        }
        let results: Vec<_> = (0..returns)
            .map(|index| {
                let index = b.constant(
                    Class::Word,
                    u64::try_from(index).expect("a small signature"),
                );
                b.binary(Binary::Add, sum, index)
            })
            .collect();
        b.ret(&results);
    });
    program.define(main, |b, _| {
        let args: Vec<_> = (1..=params)
            .map(|index| {
                b.constant(
                    Class::Word,
                    u64::try_from(index).expect("a small signature"),
                )
            })
            .collect();
        let results = b.call(function, &args);
        let mut passed = b.constant(Class::Word, 0);
        for (index, result) in results.into_iter().enumerate() {
            let expected = params * (params + 1) / 2 + index;
            let expected = b.constant(
                Class::Word,
                u64::try_from(expected).expect("a small signature"),
            );
            let equal = b.compare(Relation::Equal, result, expected);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(returns).expect("a small signature"),
        );
        let difference = b.binary(Binary::Sub, count, passed);
        b.ret(&[difference]);
    });
    program
}

const PATTERN: Class = Class::fixed(64);

/// Calls of functions with `floats` floats and `words` words. Returns zero if
/// every argument arrives.
///
/// `turned` takes the floats first and ends in a tail call to `weighed`, which
/// takes them after the words. Both also read the first float as a word.
#[must_use]
pub fn floats(floats: usize, words: usize) -> Program {
    let (mut program, main) = Program::new("main");
    let floats_first = [vec![PATTERN; floats], vec![Class::Word; words]].concat();
    let words_first = [vec![Class::Word; words], vec![PATTERN; floats]].concat();
    let weighed = program.declare("weighed", &words_first, &[Class::Word]);
    let turned = program.declare("turned", &floats_first, &[Class::Word]);
    program.define(weighed, |b, args| {
        let (words, floats) = args.split_at(words);
        let total = weigh_all(b, floats, words);
        b.ret(&[total]);
    });
    program.define(turned, |b, args| {
        let (floats, words) = args.split_at(floats);
        let total = weigh_all(b, floats, words);
        let expected = b.constant(Class::Word, weight(floats.len(), words.len()));
        let same = b.compare(Relation::Equal, total, expected);
        let wrong = b.constant(Class::Word, 0);
        b.if_(
            same,
            &[],
            |b| b.tail_call(weighed, &[words, floats].concat()),
            |b| b.ret(&[wrong]),
        );
    });
    program.define(main, |b, _| {
        let numbers = (1..=floats).map(|at| b.constant(PATTERN, pattern(at)));
        let mut args: Vec<_> = numbers.collect();
        args.extend((1..=words).map(|at| b.constant(Class::Word, small(at))));
        let total = b.call_one(turned, &args);
        let expected = b.constant(Class::Word, weight(floats, words));
        let same = b.compare(Relation::Equal, total, expected);
        let one = b.constant(Class::Word, 1);
        let differs = b.binary(Binary::Xor, same, one);
        b.ret(&[differs]);
    });
    program
}

/// Returns three numbers added together: the sum of the words, each times its
/// position from one, the bit pattern of the same sum of the floats, and the
/// bit pattern of the first float.
fn weigh_all(b: &mut Builder, floats: &[ValueId], words: &[ValueId]) -> ValueId {
    let float = |operation| Float {
        format: Format::Binary64,
        operation,
    };
    let mut sum = b.constant(PATTERN, 0);
    for (at, &value) in (1..).zip(floats) {
        let at = b.constant(PATTERN, pattern(at));
        let weighed = b.float(float(Operation::Mul), &[at, value]);
        sum = b.float(float(Operation::Add), &[sum, weighed]);
    }
    let sum = b.convert(Class::Word, sum);
    let first = b.convert(Class::Word, floats[0]);
    let mut total = b.binary(Binary::Add, sum, first);
    for (at, &value) in (1..).zip(words) {
        let at = b.constant(Class::Word, small(at));
        let weighed = b.binary(Binary::Mul, at, value);
        total = b.binary(Binary::Add, total, weighed);
    }
    total
}

/// Returns the result of [`weigh_all`] when each argument is its own position.
fn weight(floats: usize, words: usize) -> u64 {
    let squares = |count: usize| (1..=count).map(|at| at * at).sum::<usize>();
    pattern(squares(floats))
        .wrapping_add(pattern(1))
        .wrapping_add(small(squares(words)))
}

fn small(at: usize) -> u64 {
    u64::try_from(at).expect("a small signature")
}

fn pattern(at: usize) -> u64 {
    f64::from(u32::try_from(at).expect("a small signature")).to_bits()
}

const ZERO_WIDTH: Class = Class::fixed(0);
const WEIGHED: usize = 18;

/// Calls with eighteen arguments of which every other one has no bits, first
/// the even and then the odd positions.
///
/// Each argument and a returned value of no bits is read as a word. Returns the
/// number of failures.
#[must_use]
pub fn zero_width_arguments() -> Program {
    let (mut program, main) = Program::new("main");
    let spoil = program.declare("spoil", &[Class::Word; WEIGHED], &[Class::Word]);
    program.define(spoil, |b, args| {
        let sum = args[1..]
            .iter()
            .fold(args[0], |sum, &arg| b.binary(Binary::Add, sum, arg));
        b.ret(&[sum]);
    });
    let weigh = [("weigh_even", 0), ("weigh_odd", 1)].map(|(name, zero_parity)| Weigh {
        function: weigh(&mut program, name, zero_parity, spoil),
        zero_parity,
    });
    let check = program.declare("check", &[Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let zero = b.convert(ZERO_WIDTH, args[0]);
        let one = b.constant(Class::Word, 1);
        let mut failures = b.constant(Class::Word, 2);
        // `spoil` returns 18 times 9. The words are all 1, so each adds its
        // position, counted from one.
        for (weigh, expected) in weigh.into_iter().zip([162 + 90, 162 + 81]) {
            let passed: Vec<_> = (0..WEIGHED)
                .map(|at| if weigh.is_zero_width(at) { zero } else { one })
                .collect();
            let results = b.call(weigh.function, &passed);
            let expected = b.constant(Class::Word, expected);
            let equal = b.compare(Relation::Equal, results[0], expected);
            let returned = b.convert(Class::Word, results[1]);
            failures = b.binary(Binary::Sub, failures, equal);
            failures = b.binary(Binary::Add, failures, returned);
        }
        b.ret(&[failures]);
    });
    program.define(main, |b, _| {
        let seed = b.constant(Class::Word, 5);
        let failures = b.call(check, &[seed]);
        b.ret(&failures);
    });
    program
}

struct Weigh {
    function: FunctionId,
    zero_parity: usize,
}

impl Weigh {
    const fn is_zero_width(&self, at: usize) -> bool {
        at % 2 == self.zero_parity
    }
}

/// Declares a function that returns the result of `spoil` plus each parameter
/// times its position from one, and its first parameter without bits.
///
/// It calls `spoil` before it reads its parameters. The registers that they
/// arrived in may then hold other values.
fn weigh(program: &mut Program, name: &str, zero_parity: usize, spoil: FunctionId) -> FunctionId {
    let classes: Vec<_> = (0..WEIGHED)
        .map(|at| {
            if at % 2 == zero_parity {
                ZERO_WIDTH
            } else {
                Class::Word
            }
        })
        .collect();
    let weigh = program.declare(name, &classes, &[Class::Word, ZERO_WIDTH]);
    program.define(weigh, |b, args| {
        let nine = b.constant(Class::Word, 9);
        let mut total = b.call_one(spoil, &[nine; WEIGHED]);
        for (weight, &arg) in (1..).zip(args) {
            let weight = b.constant(Class::Word, weight);
            let arg = b.convert(Class::Word, arg);
            let weighed = b.binary(Binary::Mul, weight, arg);
            total = b.binary(Binary::Add, total, weighed);
        }
        b.ret(&[total, args[zero_parity]]);
    });
    weigh
}

/// Returns two addresses, as a function does that returned an owned natural
/// before legalization.
#[must_use]
pub fn pointer_pair() -> Program {
    let (mut program, main) = Program::new("main");
    let data = program.intern(&[0]);
    let pair = program.declare("pair", &[], &[Class::Address; 2]);
    program.define(pair, |b, _| {
        let pointer = b.address_of(data);
        b.ret(&[pointer, pointer]);
    });
    program.define(main, |b, _| {
        b.call(pair, &[]);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    program
}

/// A place where `count` values cross the edge of a region.
#[derive(Clone, Copy, Debug)]
pub enum Transfer {
    If,
    LoopState,
    LoopResults,
}

/// Passes `count` values across a region's edge. A target must support this
/// even if its functions return only one value.
#[must_use]
pub fn region(kind: Transfer, count: usize) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let values = vec![one; count];
        match kind {
            Transfer::If => {
                b.if_(
                    one,
                    &vec![Class::Word; count],
                    |b| b.yield_(&values),
                    |b| b.yield_(&values),
                );
            }
            Transfer::LoopState => {
                b.loop_(&values, &[], |b, _| b.break_(&[]));
            }
            Transfer::LoopResults => {
                b.loop_(&[], &vec![Class::Word; count], |b, _| b.break_(&values));
            }
        }
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    program
}
