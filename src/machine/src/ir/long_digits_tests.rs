use num_bigint::BigUint;

use super::evaluate::{RejectHost, evaluate};
use super::long_digits::long_digits;
use super::test_support::{config, fuel, no_live_objects};
use super::{Binary, Builder, Class, Program, Relation, ValueId, legalize, validate};

const BOUNDED_DIGIT: Class = Class::Bounded(barb::Bounds {
    low: 0,
    high: Some(9),
});

/// A program that returns the remainder of the natural `build` gives over a
/// large prime.
fn program(build: impl FnOnce(&mut Builder) -> ValueId) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let natural = build(b);
        let prime = b.constant(Class::Natural, (1 << 31) - 1);
        let remainder = b.binary(Binary::Mod, natural, prime);
        let remainder = b.convert(Class::Word, remainder);
        b.ret(&[remainder]);
    });
    validate(&p).unwrap();
    p
}

/// A program that starts at `start` and lets `step` put a digit after it in
/// each of `rounds` rounds.
fn built(
    start: &BigUint,
    rounds: u64,
    step: impl FnOnce(&mut Builder, ValueId, ValueId) -> ValueId,
) -> Program {
    program(|b| {
        let start = b.natural(start);
        let left = b.constant(Class::Word, rounds);
        b.loop_(&[left, start], &[Class::Natural], |b, state| {
            let [left, n] = [state[0], state[1]];
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, left, zero);
            b.exit_if(done, |b| b.break_(&[n]));
            let one = b.constant(Class::Word, 1);
            let next_left = b.binary(Binary::Sub, left, one);
            let next = step(b, n, left);
            b.continue_(&[next_left, next]);
        })[0]
    })
}

/// `n * base` and a digit that `left` gives.
fn digit_after(b: &mut Builder, n: ValueId, left: ValueId, base: u64) -> ValueId {
    let by = b.constant(Class::Natural, base);
    let product = b.binary(Binary::Mul, n, by);
    let ten = b.constant(Class::Word, 10);
    let digit = b.binary(Binary::Mod, left, ten);
    let digit = b.fit_word(BOUNDED_DIGIT, digit);
    let digit = b.convert(Class::Natural, digit);
    b.binary(Binary::Add, product, digit)
}

/// A program that adds up the digits of `start` in `base` until `test` holds of
/// what is left. `step` is given that and the sum before each digit is added.
fn taken(
    start: &BigUint,
    base: u64,
    test: impl FnOnce(&mut Builder, ValueId) -> ValueId,
    step: impl FnOnce(&mut Builder, ValueId, ValueId) -> ValueId,
) -> Program {
    program(|b| {
        let start = b.natural(start);
        let zero = b.constant(Class::Natural, 0);
        b.loop_(&[start, zero], &[Class::Natural], |b, state| {
            let [n, sum] = [state[0], state[1]];
            let done = test(b, n);
            b.exit_if(done, |b| b.break_(&[sum]));
            let by = b.constant(Class::Natural, base);
            let digit = b.binary(Binary::Mod, n, by);
            let next = b.binary(Binary::Div, n, by);
            let sum = step(b, n, sum);
            let sum = b.binary(Binary::Add, sum, digit);
            b.continue_(&[next, sum]);
        })[0]
    })
}

fn is_zero(b: &mut Builder, n: ValueId) -> ValueId {
    let zero = b.constant(Class::Natural, 0);
    b.compare(Relation::Equal, n, zero)
}

/// Naturals about a word long, about as many digits as a word gathers long,
/// and longer.
fn starts() -> Vec<BigUint> {
    let one = BigUint::from(1u8);
    let ten = BigUint::from(10u8);
    let mut starts = vec![BigUint::ZERO];
    let bits = [1u32, 31, 32, 63, 64, 65, 128, 200].map(|bits| &one << bits);
    let digits = [1u32, 9, 10, 18, 19, 20, 27, 36, 37, 38, 80].map(|digits| ten.pow(digits));
    for around in bits.into_iter().chain(digits) {
        starts.extend([&around - 1u8, around.clone(), &around + 1u8]);
    }
    starts
}

/// What `source` returns on words of `word_bits`, which has to leave nothing
/// claimed.
fn returned(source: &Program, word_bits: u16) -> Vec<BigUint> {
    let config = config(word_bits);
    let p = legalize(source, config).unwrap();
    let result = evaluate(&p, p.entry(), &[], fuel(word_bits), &mut RejectHost).unwrap();
    no_live_objects(&p, &result, config);
    result.returned().expect("a program that returns").to_vec()
}

/// Check that `source` returns the same with its digits gathered.
fn rewritten(source: &Program) {
    for word_bits in [32, 64] {
        let gathered = long_digits(source, word_bits).expect("a loop over digits");
        validate(&gathered).unwrap();
        let expected = returned(source, word_bits);
        assert_eq!(returned(&gathered, word_bits), expected, "{word_bits}");
    }
}

fn declined(source: &Program) {
    assert!(long_digits(source, 64).is_none(), "{source:?}");
}

#[test]
fn gathers_the_digits_a_natural_is_built_from() {
    for start in starts() {
        for rounds in [0, 1, 9, 19, 40] {
            rewritten(&built(&start, rounds, |b, n, left| {
                digit_after(b, n, left, 10)
            }));
        }
        // The digits of a small base may be more than the base.
        rewritten(&built(&start, 70, |b, n, left| digit_after(b, n, left, 2)));
        // A product alone puts a zero after the natural.
        rewritten(&built(&start, 50, |b, n, _| {
            let by = b.constant(Class::Natural, 3);
            b.binary(Binary::Mul, by, n)
        }));
    }
}

/// Each round reads the natural itself, or multiplies it by what no word
/// gathers.
#[test]
fn leaves_a_natural_built_from_what_is_no_digit() {
    let start = BigUint::from(7u8);
    declined(&built(&start, 5, |b, n, left| {
        let next = digit_after(b, n, left, 10);
        b.binary(Binary::Add, next, n)
    }));
    declined(&built(&start, 5, |b, n, left| {
        digit_after(b, n, left, 1 << 40)
    }));
    declined(&built(&start, 5, |b, n, left| {
        let by = b.constant(Class::Natural, 10);
        let product = b.binary(Binary::Mul, n, by);
        let any = b.convert(Class::Natural, left);
        b.binary(Binary::Add, product, any)
    }));
    declined(&built(&start, 5, |b, n, left| {
        let next = digit_after(b, n, left, 10);
        let is_even = is_zero(b, next);
        b.if_(
            is_even,
            &[Class::Natural],
            |b| b.yield_(&[n]),
            |b| b.yield_(&[next]),
        )[0]
    }));
}

#[test]
fn takes_the_digits_of_a_long_natural_from_a_word() {
    for start in starts() {
        for base in [2, 10, 100] {
            rewritten(&taken(&start, base, is_zero, |_, _, sum| sum));
        }
        let is_digit = |b: &mut Builder, n| {
            let ten = b.constant(Class::Natural, 10);
            b.compare(Relation::Less, n, ten)
        };
        rewritten(&taken(&start, 10, is_digit, |_, _, sum| sum));
    }
}

/// Each round reads more of the natural than its last digit, or tests it
/// against a number that says nothing of a long one.
#[test]
fn leaves_a_natural_read_as_a_whole() {
    let start = BigUint::from(1234u32);
    declined(&taken(&start, 10, is_zero, |b, n, sum| {
        b.binary(Binary::Add, sum, n)
    }));
    declined(&taken(&start, 10, is_zero, |b, n, sum| {
        let other = b.constant(Class::Natural, 7);
        let digit = b.binary(Binary::Mod, n, other);
        b.binary(Binary::Add, sum, digit)
    }));
    let is_below_a_hundred = |b: &mut Builder, n| {
        let hundred = b.constant(Class::Natural, 100);
        b.compare(Relation::Less, n, hundred)
    };
    declined(&taken(&start, 10, is_below_a_hundred, |_, _, sum| sum));
    declined(&taken(&start, 1 << 40, is_zero, |_, _, sum| sum));
}
