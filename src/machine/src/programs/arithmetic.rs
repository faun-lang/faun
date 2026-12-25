//! Arithmetic checks as programs that run on the target.
//!
//! Most operands are parameters of a call, so Barb can't fold the operations.
//! Each program returns zero only if every result is right, compared at full
//! width. Most programs return the number of wrong results, and have few
//! enough cases that it fits an eight-bit exit status.

use crate::ir::{Binary, Class, Direction, Program, Relation};

/// Checks an operation at the boundary values of a width that the target
/// supports. No product overflows its declared class. The divisions include
/// values with the high bit set.
#[must_use]
pub fn boundaries(bits: u16, op: Binary) -> Program {
    if bits == 0 {
        return cases(bits, op, &[(0, 0)]);
    }
    let max = u64::MAX >> (64 - bits);
    let high = 1u64 << (bits - 1);
    let mut pairs = if op == Binary::Mul {
        vec![
            (0, max),
            (max, 0),
            (1, max),
            (max, 1),
            (max / 3, 3),
            (high / 2, 2),
        ]
    } else {
        vec![
            (0, 0),
            (max, 0),
            (max, 1),
            (max, max),
            (max, high),
            (high, max),
            (max, 3),
            (1, max),
        ]
    };
    pairs.retain(|&(left, right)| left <= max && right <= max);
    cases(bits, op, &pairs)
}

/// Runs valid inputs through one arithmetic function.
///
/// The expected result is the third parameter, which System V passes in RDX. It
/// is still needed after a multiply or a divide, and those overwrite RDX.
///
/// # Panics
/// If an input overflows u64 arithmetic or subtraction is not guarded.
#[must_use]
pub fn cases(bits: u16, op: Binary, pairs: &[(u64, u64)]) -> Program {
    let class = Class::fixed(bits);
    let (mut program, main) = Program::new("main");
    let check = program.declare("check", &[class, class, class], &[Class::Word]);
    program.define(check, |b, args| {
        let actual = b.binary(op, args[0], args[1]);
        let equal = b.compare(Relation::Equal, actual, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(left, right) in pairs {
            let expected = expected(op, left, right);
            let args = [left, right, expected].map(|value| b.constant(class, value));
            let result = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, result);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(pairs.len()).expect("a few cases"),
        );
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

fn expected(op: Binary, left: u64, right: u64) -> u64 {
    match op {
        Binary::Mul => left.checked_mul(right).expect("a fitting product"),
        Binary::MulHigh => {
            u64::try_from((u128::from(left) * u128::from(right)) >> 64).expect("a word")
        }
        Binary::Div => left.checked_div(right).unwrap_or(0),
        Binary::Mod => left.checked_rem(right).unwrap_or(left),
        Binary::Add => left.checked_add(right).expect("a fitting sum"),
        Binary::Sub => left.checked_sub(right).expect("a guarded subtraction"),
        Binary::Monus => left.saturating_sub(right),
        Binary::And => left & right,
        Binary::Or => left | right,
        Binary::Xor => left ^ right,
        Binary::ShiftUp => left << right,
        Binary::ShiftDown => u32::try_from(right)
            .ok()
            .and_then(|by| left.checked_shr(by))
            .unwrap_or(0),
    }
}

/// Multiplies bytes and reads the products modulo 256.
///
/// The product's class is wide enough for both inputs. The explicit conversion
/// to a byte lets a target compute only the low byte. A fixed-width class alone
/// never makes arithmetic wrap.
///
/// # Panics
/// If the fixed test corpus cannot fit in a machine word.
#[must_use]
pub fn byte_products() -> Program {
    let byte = Class::fixed(8);
    let product = Class::fixed(16);
    let (mut program, main) = Program::new("main");
    let check = program.declare("low_product", &[byte, byte, byte], &[Class::Word]);
    program.define(check, |b, args| {
        let wide = b.binary_at(product, Binary::Mul, args[0], args[1]);
        let low = b.convert(byte, wide);
        let equal = b.compare(Relation::Equal, low, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let cases: [(u64, u64); 7] = [
            (0, 255),
            (1, 255),
            (2, 128),
            (3, 85),
            (17, 17),
            (129, 2),
            (255, 255),
        ];
        let mut passed = b.constant(Class::Word, 0);
        for (left, right) in cases {
            let expected = (left * right) & 0xff;
            let args = [left, right, expected].map(|value| b.constant(byte, value));
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(cases.len()).expect("a few cases"),
        );
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Averages two bytes through a nine-bit sum.
///
/// The sum is halved before it is converted back to eight bits. If the sum
/// carries, adding modulo 256 and then halving gives another result.
///
/// # Panics
/// If the fixed test corpus cannot fit in a machine word.
#[must_use]
pub fn widened_byte_average() -> Program {
    let byte = Class::fixed(8);
    let sum = Class::fixed(9);
    let (mut program, main) = Program::new("main");
    let check = program.declare("average", &[byte, byte, byte], &[Class::Word]);
    program.define(check, |b, args| {
        let wide = b.binary_at(sum, Binary::Add, args[0], args[1]);
        let shifted = b.shift(sum, Direction::Down, wide, 1);
        let average = b.convert(byte, shifted);
        let equal = b.compare(Relation::Equal, average, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let cases: [(u64, u64); 7] = [
            (0, 0),
            (0, 255),
            (1, 2),
            (100, 200),
            (127, 129),
            (254, 255),
            (255, 255),
        ];
        let mut passed = b.constant(Class::Word, 0);
        for (left, right) in cases {
            let expected = left.midpoint(right);
            let args = [left, right, expected].map(|value| b.constant(byte, value));
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(cases.len()).expect("a few cases"),
        );
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Truncates to seven bits, then squares the result in a wider class. Widening
/// the operand must not truncate it to its old width.
#[must_use]
pub fn odd_conversion() -> Program {
    let small = Class::fixed(7);
    let wide = Class::fixed(15);
    let (mut program, main) = Program::new("main");
    let check = program.declare("convert", &[wide], &[Class::Word]);
    program.define(check, |b, args| {
        let low = b.convert(small, args[0]);
        let square = b.binary_at(wide, Binary::Mul, low, low);
        let expected = b.constant(wide, 127 * 127);
        let equal = b.compare(Relation::Equal, square, expected);
        let one = b.constant(Class::Word, 1);
        let failure = b.binary(Binary::Sub, one, equal);
        b.ret(&[failure]);
    });
    program.define(main, |b, _| {
        let input = b.constant(wide, 511);
        let result = b.call(check, &[input]);
        b.ret(&result);
    });
    program
}

/// Truncates to nine bits, then converts to a class that the result already
/// fits. The second conversion drops no bits, so the target must not skip the
/// first one, even though the second class is no wider.
#[must_use]
pub fn narrows_before_a_conversion_that_keeps() -> Program {
    let nine = Class::fixed(9);
    let top = Class::Bounded(barb::Bounds {
        low: 511,
        high: Some(511),
    });
    let (mut program, main) = Program::new("main");
    let check = program.declare("convert", &[Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let low = b.convert(nine, args[0]);
        let kept = b.convert(top, low);
        let expected = b.constant(Class::Word, 511);
        let equal = b.compare(Relation::Equal, kept, expected);
        let one = b.constant(Class::Word, 1);
        let failure = b.binary(Binary::Sub, one, equal);
        b.ret(&[failure]);
    });
    program.define(main, |b, _| {
        let input = b.constant(Class::Word, 1023);
        let result = b.call(check, &[input]);
        b.ret(&result);
    });
    program
}

/// Converts words to `Fixed0`, which has no bits, and back to a word. Comparing
/// the whole word checks that the 6502 clears both bytes.
#[must_use]
pub fn zero_conversion() -> Program {
    let (mut program, main) = Program::new("main");
    let check = program.declare("convert", &[Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let narrowed = b.convert(Class::fixed(0), args[0]);
        let promoted = b.convert(Class::Word, narrowed);
        let zero = b.constant(Class::Word, 0);
        let equal = b.compare(Relation::Equal, promoted, zero);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for input in [0, 1, 255, 256, 65535] {
            let input = b.constant(Class::Word, input);
            let equal = b.call_one(check, &[input]);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, 5);
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Divides by zero, where the divisor is the second result of a call.
///
/// A target that identifies a call's later results by position must not read
/// that position as the divisor. It would then omit the test for zero.
#[must_use]
pub fn divides_by_a_later_call_result() -> Program {
    let (mut program, main) = Program::new("main");
    let pair = program.declare("pair", &[Class::Word], &[Class::Word, Class::Word]);
    program.define(pair, |b, args| b.ret(&[args[0], args[0]]));
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let divisor = b.call(pair, &[zero])[1];
        let seven = b.constant(Class::Word, 7);
        let remainder = b.binary(Binary::Mod, seven, divisor);
        let quotient = b.binary(Binary::Div, seven, divisor);
        let kept = b.compare(Relation::Equal, remainder, seven);
        let zeroed = b.compare(Relation::Equal, quotient, zero);
        let passed = b.binary(Binary::Add, kept, zeroed);
        let count = b.constant(Class::Word, 2);
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Adds zero and a constant, in both orders, and reads each sum.
///
/// A target may emit no instruction for such a sum. The result must still be
/// where its reader expects it.
#[must_use]
pub fn adds_constants_to_zero() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let digit = b.constant(Class::fixed(6), 48);
        let expected = b.constant(Class::Word, 48);
        let mut failures = b.constant(Class::Word, 4);
        for class in [Class::fixed(0), Class::fixed(6)] {
            let zero = b.constant(class, 0);
            for (left, right) in [(zero, digit), (digit, zero)] {
                let sum = b.binary_at(Class::fixed(6), Binary::Add, left, right);
                let equal = b.compare(Relation::Equal, sum, expected);
                failures = b.binary(Binary::Sub, failures, equal);
            }
        }
        b.ret(&[failures]);
    });
    program
}

/// Narrows a word to a byte in one arm of a branch. Both the word and the
/// branch's result are still needed after a call. Returns the number of inputs
/// that gave the wrong low byte.
///
/// A target with few registers keeps both in memory. It must write the byte to
/// the result even though the byte itself is unchanged.
#[must_use]
pub fn narrows_across_calls() -> Program {
    let byte = Class::fixed(8);
    let (mut program, main) = Program::new("main");
    let same = program.declare("same", &[Class::Word], &[Class::Word]);
    program.define(same, |b, args| b.ret(&[args[0]]));
    let check = program.declare("narrow", &[Class::Word, Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let word = b.call_one(same, &[args[0]]);
        let narrows = b.call_one(same, &[args[1]]);
        let narrowed = b.if_(
            narrows,
            &[byte],
            |b| {
                let low = b.convert(byte, word);
                b.yield_(&[low]);
            },
            |b| {
                let other = b.constant(byte, 3);
                b.yield_(&[other]);
            },
        );
        let expected = b.call_one(same, &[args[0]]);
        let expected = b.convert(byte, expected);
        let equal = b.compare(Relation::Equal, narrowed[0], expected);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let inputs = [4, 200, 255, 256 + 7, 65535];
        let narrows = b.constant(Class::Word, 1);
        let mut failures = b.constant(Class::Word, 5);
        for input in inputs {
            let input = b.constant(Class::Word, input);
            let equal = b.call_one(check, &[input, narrows]);
            failures = b.binary(Binary::Sub, failures, equal);
        }
        b.ret(&[failures]);
    });
    program
}

/// Adds a value to itself, with a carry from the low byte to the high one.
///
/// A target may lower this to a shift, which has to move the top bit of the low
/// byte into the next byte. The value is a parameter, because the sum of two
/// constants would be folded.
///
/// # Panics
/// If there are more cases than a count can hold.
#[must_use]
pub fn doubles_across_bytes() -> Program {
    let narrow = Class::fixed(15);
    let wide = Class::fixed(16);
    let (mut program, main) = Program::new("main");
    let check = program.declare("double", &[narrow, wide], &[Class::Word]);
    program.define(check, |b, args| {
        let doubled = b.binary_at(wide, Binary::Add, args[0], args[0]);
        let equal = b.compare(Relation::Equal, doubled, args[1]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        // No carry, the lowest bit that carries, a full low byte, and every bit
        // of the narrow class.
        let cases = [
            (0x0034, 0x0068),
            (0x0080, 0x0100),
            (0x00ff, 0x01fe),
            (0x7fff, 0xfffe),
        ];
        for (input, expected) in cases {
            let input = b.constant(narrow, input);
            let expected = b.constant(wide, expected);
            let equal = b.call_one(check, &[input, expected]);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(cases.len()).expect("a few cases"),
        );
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Multiplies and divides by powers of two, which targets lower to shifts.
///
/// The distances are below, at and above eight bits. A target that keeps the
/// value in two bytes shifts them one at a time, and bits have to cross between
/// them. The divided value also has low bits that must be dropped.
///
/// # Panics
/// If there are more cases than a count can hold.
#[must_use]
pub fn shifts_by_powers_of_two() -> Program {
    const PLACES: [u32; 5] = [1, 2, 7, 8, 14];
    let wide = Class::fixed(16);
    let (mut program, main) = Program::new("main");
    let mut checks = vec![];
    for by in PLACES {
        let up = program.declare(&format!("up{by}"), &[wide, wide], &[Class::Word]);
        program.define(up, |b, args| {
            let places = b.constant(wide, 1 << by);
            let moved = b.binary_at(wide, Binary::Mul, args[0], places);
            let equal = b.compare(Relation::Equal, moved, args[1]);
            b.ret(&[equal]);
        });
        let down = program.declare(&format!("down{by}"), &[wide, wide], &[Class::Word]);
        program.define(down, |b, args| {
            let places = b.constant(wide, 1 << by);
            let moved = b.binary_at(wide, Binary::Div, args[0], places);
            let equal = b.compare(Relation::Equal, moved, args[1]);
            b.ret(&[equal]);
        });
        checks.push((by, up, down));
    }
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(by, up, down) in &checks {
            // With two bits set, a left shift can cross the byte boundary.
            let args = [b.constant(wide, 3), b.constant(wide, 3 << by)];
            let status = b.call_one(up, &args);
            passed = b.binary(Binary::Add, passed, status);
            // This value has low bits to drop and high bits that cross the byte
            // boundary.
            let args = [b.constant(wide, 0xBEEF), b.constant(wide, 0xBEEF >> by)];
            let status = b.call_one(down, &args);
            passed = b.binary(Binary::Add, passed, status);
        }
        let count = b.constant(
            Class::Word,
            u64::try_from(2 * checks.len()).expect("a few cases"),
        );
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// Doubles a byte, then reads the original number again.
///
/// A target can double a byte with one shift, which overwrites the register
/// that held the number. If the target tracks which values its registers hold,
/// it must forget that one. Otherwise the next read gets the doubled value. The
/// operands are constants because the bug is in reusing a loaded constant.
#[must_use]
pub fn doubles_then_reads_the_same_number() -> Program {
    let byte = Class::fixed(8);
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let two = b.constant(byte, 2);
        let doubled = b.binary_at(byte, Binary::Add, two, two);
        let five = b.constant(byte, 5);
        let apart = b.binary_at(byte, Binary::Add, two, five);
        let total = b.binary_at(byte, Binary::Add, doubled, apart);
        let expected = b.constant(byte, 11);
        let wrong = b.binary_at(byte, Binary::Sub, total, expected);
        let wrong = b.convert(Class::Word, wrong);
        b.ret(&[wrong]);
    });
    program
}

/// Keeps enough products live to use the 6502 location that once overlapped the
/// argument count. Arithmetic must not change platform state.
///
/// The program is run with an argument count of one, which is compared after
/// all the products.
#[must_use]
pub fn preserves_host_count() -> Program {
    let (mut program, main) = Program::new("main");
    let argument_count = super::declare_argument_count(&mut program);
    program.define(main, |b, _| {
        let argc = b.call_one(argument_count, &[]);
        let two = b.constant(Class::Word, 2);
        let three = b.constant(Class::Word, 3);
        let products: Vec<_> = (0..12).map(|_| b.binary(Binary::Mul, two, three)).collect();
        let one = b.constant(Class::Word, 1);
        let mut total = b.constant(Class::Word, 0);
        for product in products {
            total = b.binary(Binary::Add, total, product);
        }
        let expected = b.constant(Class::Word, 72);
        let correct = b.compare(Relation::Equal, total, expected);
        let preserved = b.compare(Relation::Equal, argc, one);
        let passed = b.binary(Binary::Add, correct, preserved);
        let failures = b.binary(Binary::Sub, two, passed);
        b.ret(&[failures]);
    });
    program
}
