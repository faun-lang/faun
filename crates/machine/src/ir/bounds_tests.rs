use super::{
    Binary, Class, Offset, Program, Relation, ValueId, Width, conversions_taking_nothing,
    nonzero_divisors,
};

#[test]
fn keeps_a_proven_fit_without_eliding_an_unproven_conversion() {
    let (mut program, main) = Program::new_with_params("main", &[("count", Class::Word)]);
    let mut proven = None;
    let mut truncated = None;
    program.define(main, |b, args| {
        let count = args[0];
        proven = Some(b.fit_word(Class::fixed(8), count));
        truncated = Some(b.convert(Class::fixed(4), count));
        b.ret(&[count]);
    });
    let whole = conversions_taking_nothing(&program);
    assert!(whole[proven.unwrap().index()]);
    assert!(!whole[truncated.unwrap().index()]);
}

/// `v < 4` bounds `v` in the arm where it holds, so two bits keep all of
/// it there; in the other arm, and before the branch, they need not.
#[test]
fn bounds_operands_in_true_branch() {
    let (mut program, main) = Program::new_with_params("main", &[("count", Class::Word)]);
    let two_bits = Class::fixed(2);
    let (mut before, mut under, mut over) = (None, None, None);
    program.define(main, |b, args| {
        let count = args[0];
        before = Some(b.convert(two_bits, count));
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, count, four);
        let kept = b.if_(
            below,
            &[two_bits],
            |b| {
                let bounds = b.convert(two_bits, count);
                under = Some(bounds);
                b.yield_(&[bounds]);
            },
            |b| {
                let bounds = b.convert(two_bits, count);
                over = Some(bounds);
                b.yield_(&[bounds]);
            },
        );
        let wide = b.convert(Class::Word, kept[0]);
        b.ret(&[wide]);
    });
    let whole = conversions_taking_nothing(&program);
    assert!(!whole[before.unwrap().index()]);
    assert!(whole[under.unwrap().index()]);
    assert!(!whole[over.unwrap().index()]);
}

#[test]
fn bounds_operands_in_false_branch() {
    let (mut program, main) = Program::new_with_params("main", &[("count", Class::Word)]);
    let two_bits = Class::fixed(2);
    let (mut above, mut at_most) = (None, None);
    program.define(main, |b, args| {
        let count = args[0];
        let three = b.constant(Class::Word, 3);
        let exceeds = b.compare(Relation::Less, three, count);
        let kept = b.if_(
            exceeds,
            &[two_bits],
            |b| {
                let bounds = b.convert(two_bits, count);
                above = Some(bounds);
                b.yield_(&[bounds]);
            },
            |b| {
                let bounds = b.convert(two_bits, count);
                at_most = Some(bounds);
                b.yield_(&[bounds]);
            },
        );
        let wide = b.convert(Class::Word, kept[0]);
        b.ret(&[wide]);
    });
    let whole = conversions_taking_nothing(&program);
    assert!(!whole[above.unwrap().index()]);
    assert!(whole[at_most.unwrap().index()]);
}

/// A byte a load read is below what eight bits keep, wherever it is read,
/// and a word it read is not.
/// Whether converting `any & below` and `below + step` to a byte takes
/// nothing off, where the two have as many bits as given.
fn whole_masked_and_summed(below: u16, step: u16) -> [bool; 2] {
    let number = Class::fixed(64);
    let (mut program, main) = Program::new_with_params(
        "main",
        &[
            ("any", number),
            ("below", Class::fixed(below)),
            ("step", Class::fixed(step)),
        ],
    );
    let mut converted = None;
    program.define(main, |b, args| {
        let byte = Class::fixed(8);
        let masked = b.binary_at(number, Binary::And, args[0], args[1]);
        let summed = b.binary_at(number, Binary::Add, args[1], args[2]);
        let bytes = [masked, summed].map(|value| b.convert(byte, value));
        converted = Some(bytes);
        let bytes = b.binary_at(byte, Binary::Xor, bytes[0], bytes[1]);
        let wide = b.convert(Class::Word, bytes);
        b.ret(&[wide]);
    });
    let whole = conversions_taking_nothing(&program);
    converted.unwrap().map(|value| whole[value.index()])
}

/// An index into a table of a power of two is a hash masked by its size
/// less one, which the size bounds.
#[test]
fn bounds_a_mask_by_either_side_and_a_sum_by_its_total() {
    assert_eq!(whole_masked_and_summed(7, 7), [true, true]);
    assert_eq!(whole_masked_and_summed(8, 1), [true, false]);
    assert_eq!(whole_masked_and_summed(9, 1), [false, false]);
    // The largest sum passes 64 bits.
    assert_eq!(whole_masked_and_summed(64, 1), [false, false]);
}

#[test]
fn bounds_subword_load() {
    let (mut program, main) = Program::new_with_params("main", &[("address", Class::Word)]);
    let (mut byte, mut word) = (None, None);
    program.define(main, |b, args| {
        let read = b.load(Width::Byte, args[0], Offset::Bytes(0));
        byte = Some(b.convert(Class::fixed(8), read));
        let whole = b.load(Width::Word, args[0], Offset::Bytes(0));
        word = Some(b.convert(Class::fixed(8), whole));
        let wide = b.convert(Class::Word, byte.unwrap());
        b.ret(&[wide]);
    });
    let whole = conversions_taking_nothing(&program);
    assert!(whole[byte.unwrap().index()]);
    assert!(!whole[word.unwrap().index()]);
}

/// Euclid's loop, `gcd(a, b) = if b == 0 then a else gcd(b, a % b)`: the
/// remainder is taken only where `b` is not zero. Before the loop, the
/// same remainder by `b` may divide by zero.
#[test]
fn a_divisor_tested_against_zero_is_not_zero_in_the_other_arm() {
    let (mut program, main) =
        Program::new_with_params("main", &[("a", Class::Word), ("b", Class::Word)]);
    let (mut before, mut inside) = (None, None);
    program.define(main, |b, args| {
        before = Some(b.binary(Binary::Mod, args[0], args[1]));
        let answer = b.loop_(&[args[0], args[1]], &[Class::Word], |b, state| {
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, state[1], zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[state[0]]),
                |b| {
                    let rest = b.binary(Binary::Mod, state[0], state[1]);
                    inside = Some(rest);
                    b.continue_(&[state[1], rest]);
                },
            );
        });
        let total = b.binary(Binary::Add, answer[0], before.unwrap());
        b.ret(&[total]);
    });
    let nonzero = nonzero_divisors(&program);
    assert!(nonzero[inside.unwrap().index()]);
    assert!(!nonzero[before.unwrap().index()]);
}

/// A loop dividing by its parameter, which starts at `start` and is passed
/// on as `next` where `next` is tested and found not zero, or as itself.
fn divides_by_a_parameter(start: u64, tests_next: bool) -> (Program, ValueId) {
    let (mut program, main) = Program::new_with_params("main", &[("n", Class::Word)]);
    let mut divided = None;
    program.define(main, |b, args| {
        let first = b.constant(Class::Word, start);
        let answer = b.loop_(&[first, args[0]], &[Class::Word], |b, state| {
            let quotient = b.binary(Binary::Div, state[1], state[0]);
            divided = Some(quotient);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Sub, state[0], one);
            let zero = b.constant(Class::Word, 0);
            let tested = if tests_next { next } else { quotient };
            let done = b.compare(Relation::Equal, tested, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[quotient]),
                |b| b.continue_(&[next, quotient]),
            );
        });
        b.ret(&answer);
    });
    (program, divided.unwrap())
}

/// A count down that stops before zero is never zero, so dividing by it
/// needs no test; one that starts at zero, or that the loop passes on
/// without testing it, may be zero.
#[test]
fn a_loop_parameter_never_passed_zero_is_not_zero() {
    let (program, divided) = divides_by_a_parameter(10, true);
    assert!(nonzero_divisors(&program)[divided.index()]);
    let (program, divided) = divides_by_a_parameter(0, true);
    assert!(!nonzero_divisors(&program)[divided.index()]);
    let (program, divided) = divides_by_a_parameter(10, false);
    assert!(!nonzero_divisors(&program)[divided.index()]);
}
