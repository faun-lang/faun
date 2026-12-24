//! Tests of this target's own limits; conformance cases and size baselines
//! are shared.
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use faun_machine::ir::{
    Binary, Builder, Class, Direction, FunctionId, Offset, Program, Relation, Returns, ValueId,
    Width,
};
use faun_machine::platform::WIDE_PRODUCT;
use faun_machine::targets::Target;

use crate::{Mos6502, T0, T1};
use shared::{narrow, wide};

#[path = "../../../machine/tests/support/backend.rs"]
mod shared;

const TARGET: Mos6502 = Mos6502::Sim65;
const RUNNER: Option<&str> = Some("sim65");

fn code(program: &Program) -> Vec<u8> {
    TARGET
        .compile_machine_ir(program)
        .expect("scalar compilation")
}

#[test]
fn byte_arithmetic_uses_6502_carry() {
    // White Flame's fifteen-byte multiply loop.
    const BYTE_MULTIPLY: &[u8] = &[
        0xA9, 0x00, 0xF0, 0x05, 0x18, 0x65, T0, 0x06, T0, 0x46, T1, 0xB0, 0xF7, 0xD0, 0xF8,
    ];
    let product = code(&faun_machine::programs::arithmetic::byte_products());
    assert!(
        product
            .windows(BYTE_MULTIPLY.len())
            .any(|bytes| bytes == BYTE_MULTIPLY),
        "low-byte products should use the fifteen-byte loop"
    );

    let average = code(&faun_machine::programs::arithmetic::widened_byte_average());
    assert!(
        average
            .windows(6)
            .any(|bytes| { matches!(bytes, [0x18, 0x65, _, 0x6A, 0x85, _]) }),
        "a widened byte sum should rotate its carry directly into the quotient"
    );
}

/// How many of `cases` a product of `left` and `right`, each of its
/// class, gets wrong.
fn products(left: Class, right: Class, cases: &[(u64, u64)]) -> Program {
    let (mut program, main) = Program::new("main");
    let check = program.declare("product", &[left, right, Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let product = b.binary_at(Class::fixed(16), Binary::Mul, args[0], args[1]);
        let equal = b.compare(Relation::Equal, product, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(x, y) in cases {
            let args = [
                b.constant(left, x),
                b.constant(right, y),
                b.constant(Class::Word, x * y),
            ];
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn multiplies_two_bytes_in_eight_steps() {
    // ldx #8; lsr T1; bcc +3; clc; adc T0; ror a; ror T1; dex; bne -11
    const EIGHT_STEPS: &[u8] = &[
        0xA2, 0x08, 0x46, T1, 0x90, 0x03, 0x18, 0x65, T0, 0x6A, 0x66, T1, 0xCA, 0xD0, 0xF5,
    ];
    let has_steps = |program: &Program| {
        code(program)
            .windows(EIGHT_STEPS.len())
            .any(|bytes| bytes == EIGHT_STEPS)
    };
    let byte = Class::fixed(8);
    let bytes = products(
        byte,
        byte,
        &[(0, 255), (1, 255), (255, 255), (183, 93), (128, 2)],
    );
    assert!(has_steps(&bytes), "two bytes take eight steps");
    assert_eq!(shared::status(&bytes), 0);
    // A word's product takes a step for each of its bits.
    let word = products(Class::fixed(9), byte, &[(256, 255), (300, 200), (511, 1)]);
    assert!(!has_steps(&word), "a word takes sixteen steps");
    assert_eq!(shared::status(&word), 0);
}

/// How many of `cases` the product of two words, taken at each of `sites`
/// places, gets wrong: each place multiplies by a number one larger.
fn word_products(sites: u64, cases: &[(u64, u64)]) -> Program {
    let word = Class::fixed(16);
    let (mut program, main) = Program::new("main");
    let check = program.declare("products", &[word, word, word], &[Class::Word]);
    program.define(check, |b, args| {
        let mut sum = b.constant(word, 0);
        let mut by = args[1];
        for _ in 0..sites {
            let product = b.binary_at(word, Binary::Mul, args[0], by);
            sum = b.binary_at(word, Binary::Add, sum, product);
            let one = b.constant(word, 1);
            by = b.binary_at(word, Binary::Add, by, one);
        }
        let equal = b.compare(Relation::Equal, sum, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(x, y) in cases {
            let expected = (0..sites).map(|at| x * (y + at)).sum::<u64>() % 0x1_0000;
            let args = [
                b.constant(word, x),
                b.constant(word, y),
                b.constant(word, expected),
            ];
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn writes_a_loop_two_places_need_once_and_calls_it() {
    // ldx #16; lsr T1+1; ror T1: the head of the sixteen steps.
    const HEAD: &[u8] = &[0xA2, 0x10, 0x46, T1 + 1, 0x66, T1];
    // Where each copy of the steps starts, and whether it returns at its end.
    let copies = |program: &Program| {
        let code = code(program);
        code.windows(HEAD.len())
            .enumerate()
            .filter(|(_, bytes)| *bytes == HEAD)
            .map(|(at, _)| {
                let end = code[at..]
                    .windows(2)
                    .position(|pair| pair[0] == 0xCA && pair[1] == 0xD0)
                    .expect("the steps end in dex; bne");
                code.get(at + end + 3) == Some(&0x60)
            })
            .collect::<Vec<_>>()
    };
    let cases = &[(3, 5), (300, 200), (65_535, 1)];
    let once = word_products(1, cases);
    assert_eq!(copies(&once), [false], "one place writes the steps in line");
    assert_eq!(shared::status(&once), 0);
    let thrice = word_products(3, cases);
    assert_eq!(copies(&thrice), [true], "three places call one copy");
    assert_eq!(shared::status(&thrice), 0);
}

/// How many words of `x` times each power of `y` up to `sites` the target's
/// product of two 64-bit numbers gets wrong, over `cases`.
fn wide_products(sites: usize, cases: &[(u64, u64)]) -> Program {
    const WORDS: usize = 4;
    let numbers = [Class::Word; 2 * WORDS];
    let (mut program, main) = Program::new("main");
    let returns = Returns::Values(&numbers[..WORDS]);
    let multiply = program.external(WIDE_PRODUCT, &numbers, returns);
    let powers = program.declare("powers", &numbers, &numbers[..WORDS]);
    program.define(powers, |b, args| {
        let (x, y) = args.split_at(WORDS);
        let product = (0..sites).fold(x.to_vec(), |product, _| {
            b.call(multiply, &[&product, y].concat())
        });
        b.ret(&product);
    });
    program.define(main, |b, _| {
        let words = |b: &mut Builder, number: u64| {
            [0, 16, 32, 48].map(|at| b.constant(Class::Word, number >> at & 0xFFFF))
        };
        let mut wrong = b.constant(Class::Word, 0);
        for &(x, y) in cases {
            let args = [words(b, x), words(b, y)].concat();
            let expected = (0..sites).fold(x, |product, _| product.wrapping_mul(y));
            let expected = words(b, expected);
            for (word, expected) in b.call(powers, &args).into_iter().zip(expected) {
                let differs = b.compare(Relation::Less, word, expected);
                wrong = b.binary(Binary::Add, wrong, differs);
                let differs = b.compare(Relation::Less, expected, word);
                wrong = b.binary(Binary::Add, wrong, differs);
            }
        }
        b.ret(&[wrong]);
    });
    program
}

#[test]
fn multiplies_two_wide_numbers_in_one_routine() {
    let cases = &[
        (0, u64::MAX),
        (1, u64::MAX),
        (u64::MAX, u64::MAX),
        (0x9e37_79b9_7f4a_7c15, 0xc6a4_a793_5bd1_e995),
        (0x0000_0001_0000_0001, 0xFFFF_FFFF_0000_0100),
    ];
    let [once, thrice] = [1, 3].map(|sites| wide_products(sites, cases));
    assert_eq!(shared::status(&once), 0);
    assert_eq!(shared::status(&thrice), 0);
    let grows = code(&thrice).len() - code(&once).len();
    assert!(
        grows < 200,
        "two more products take {grows} bytes, so one copy"
    );
}

/// How many of `cases` joining `low` with `high` shifted up by eight gets
/// wrong, each of its class.
fn joined(low: Class, high: Class, cases: &[(u64, u64)]) -> Program {
    let (mut program, main) = Program::new("main");
    let check = program.declare("joined", &[low, high, Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let shifted = b.shift(Class::fixed(16), Direction::Up, args[1], 8);
        let pair = b.binary_at(Class::fixed(16), Binary::Or, args[0], shifted);
        let equal = b.compare(Relation::Equal, pair, args[2]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(x, y) in cases {
            let args = [
                b.constant(low, x),
                b.constant(high, y),
                b.constant(Class::Word, x | y << 8),
            ];
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn joins_two_bytes_as_a_pair() {
    // lda low; ldx high; sta pair; stx pair + 1
    let copied = |program: &Program| {
        code(program).windows(8).any(|bytes| {
            matches!(bytes, [0xA5, _, 0xA6, _, 0x85, at, 0x86, next] if *next == at.wrapping_add(1))
        })
    };
    let byte = Class::fixed(8);
    let bytes = joined(byte, byte, &[(0x34, 0x12), (0xFF, 0), (0, 0xFF)]);
    assert!(copied(&bytes), "two bytes are a pair's halves");
    assert_eq!(shared::status(&bytes), 0);
    // A high part held in nine bits could reach past the pair's high byte.
    let wider = joined(byte, Class::fixed(9), &[(0x34, 0x12), (0xFF, 0x80)]);
    assert!(!copied(&wider), "a wider high part is shifted");
    assert_eq!(shared::status(&wider), 0);
}

/// How many of `cases` adding two words, each joined from two bytes
/// computed before either word, gets wrong.
fn joined_sum(cases: &[(u64, u64)]) -> Program {
    let byte = Class::fixed(8);
    let word = Class::fixed(16);
    let (mut program, main) = Program::new("main");
    let check = program.declare(
        "joined",
        &[byte, byte, byte, byte, byte, Class::Word],
        &[Class::Word],
    );
    program.define(check, |b, args| {
        let parts: Vec<ValueId> = (0..4)
            .map(|at| b.binary_at(byte, Binary::Xor, args[at], args[4]))
            .collect();
        let mut words = Vec::new();
        for pair in parts.chunks(2) {
            let shifted = b.shift(word, Direction::Up, pair[1], 8);
            words.push(b.binary_at(word, Binary::Or, pair[0], shifted));
        }
        let sum = b.binary_at(Class::Word, Binary::Add, words[0], words[1]);
        let equal = b.compare(Relation::Equal, sum, args[5]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &(x, y) in cases {
            let mut args: Vec<ValueId> = [x & 0xFF, x >> 8, y & 0xFF, y >> 8]
                .into_iter()
                .map(|part| b.constant(byte, part ^ 0x5A))
                .collect();
            args.push(b.constant(byte, 0x5A));
            args.push(b.constant(Class::Word, x + y));
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn joins_a_pair_where_its_low_byte_lies() {
    // lda low; ldx high; sta pair; stx pair + 1
    let copied = code(&joined_sum(&[(0x1234, 0x0101)]))
        .windows(8)
        .any(|bytes| {
            matches!(bytes, [0xA5, _, 0xA6, _, 0x85, at, 0x86, next] if *next == at.wrapping_add(1))
        });
    assert!(!copied, "only the high byte is written");
    let program = joined_sum(&[(0x1234, 0x0101), (0xFF, 0x01), (0x7FFF, 0x7FFF), (0, 0)]);
    assert_eq!(shared::status(&program), 0);
}

/// How many of `cases` adding `x` to whether it is in `64..192`, as the
/// choice `if x < 64 then 0 else if x < 192 then inside else 0`, gets
/// wrong.
fn banded(inside: u64, cases: &[u64]) -> Program {
    let byte = Class::fixed(8);
    let (mut program, main) = Program::new("main");
    let check = program.declare("banded", &[byte, Class::Word], &[Class::Word]);
    program.define(check, |b, args| {
        let x = args[0];
        let chosen = band_choice(b, x, inside);
        let sum = b.binary_at(Class::fixed(9), Binary::Add, x, chosen);
        let equal = b.compare(Relation::Equal, sum, args[1]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for &x in cases {
            let within = if (64..192).contains(&x) { inside } else { 0 };
            let args = [b.constant(byte, x), b.constant(Class::Word, x + within)];
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

/// `if x < 64 then 0 else if x < 192 then inside else 0`.
fn band_choice(b: &mut Builder, x: ValueId, inside: u64) -> ValueId {
    let (byte, two) = (Class::fixed(8), Class::fixed(2));
    let low = b.constant(byte, 64);
    let below = b.compare(Relation::Less, x, low);
    let leaf = |b: &mut Builder, number: u64| {
        let number = b.constant(two, number);
        b.yield_(&[number]);
    };
    b.if_(
        below,
        &[two],
        |b| leaf(b, 0),
        |b| {
            let high = b.constant(byte, 192);
            let within = b.compare(Relation::Less, x, high);
            let inner = b.if_(within, &[two], |b| leaf(b, inside), |b| leaf(b, 0));
            b.yield_(&inner);
        },
    )[0]
}

/// How many times `program` writes zero where it writes `number`.
fn zeros_beside(program: &Program, number: u8) -> usize {
    let code = code(program);
    let written = |value: u8| {
        code.windows(4)
            .filter(move |bytes| bytes[..3] == [0xA9, value, 0x85])
            .map(|bytes| bytes[3])
    };
    let place = written(number).next().expect("the number written");
    written(0).filter(|&at| at == place).count()
}

#[test]
fn writes_each_bit_of_a_nested_choice_once() {
    let cases = [0, 63, 64, 100, 191, 192, 255];
    let bits = banded(1, &cases);
    assert_eq!(zeros_beside(&bits, 1), 1, "the zero arms share one write");
    assert_eq!(shared::status(&bits), 0);
    // A choice of zero or two writes each arm's number in the arm.
    let twos = banded(2, &cases);
    assert_eq!(zeros_beside(&twos, 2), 2);
    assert_eq!(shared::status(&twos), 0);
}

#[test]
fn rotates_values_across_loop_edge() {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let word = Class::Word;
        let start: Vec<_> = [1, 2, 3, 4, 6]
            .into_iter()
            .map(|number| b.constant(word, number))
            .collect();
        let zero = b.constant(word, 0);
        let one = b.constant(word, 1);
        let left = b.loop_(&start, &[word; 4], |b, values| {
            let &[first, second, third, fourth, turns] = values else {
                unreachable!("the loop must carry five values")
            };
            let done = b.compare(Relation::Equal, turns, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[second, first, fourth, third]),
                |b| {
                    let fewer = b.binary(Binary::Sub, turns, one);
                    b.continue_(&[second, third, fourth, first, fewer]);
                },
            );
        });
        // Six rotations of four give 3, 4, 1, 2, and the break swaps them to
        // 4, 3, 2, 1; weighted 1, 2, 4 and 8, they sum to 26.
        let mut status = left[3];
        for &next in left[..3].iter().rev() {
            status = b.binary(Binary::Add, status, status);
            status = b.binary(Binary::Add, status, next);
        }
        b.ret(&[status]);
    });
    let Run {
        status,
        stderr: said,
        ..
    } = run_reporting(&program);
    assert_eq!(status, Some(26), "{said}");
}

/// A count down from 200 beside a count of its odd steps, which two
/// `continue`s carry on: one the count plus one, the other the count
/// itself. The count down is read by more than a test, so it stays in its
/// place and steps there; the count of odd steps is broken out with, read
/// after the loop, and is kept in `X`.
fn counted_odd() -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let start = [b.constant(byte, 200), b.constant(byte, 0)];
        let zero = b.constant(byte, 0);
        let one = b.constant(byte, 1);
        let odd = b.loop_(&start, &[byte], |b, values| {
            let &[left, count] = values else {
                unreachable!("the loop must carry two values")
            };
            let done = b.compare(Relation::Equal, left, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[count]),
                |b| {
                    let low = b.binary_at(byte, Binary::And, left, one);
                    let less = b.binary_at(byte, Binary::Sub, left, one);
                    let even = b.compare(Relation::Equal, low, zero);
                    b.if_(
                        even,
                        &[],
                        |b| b.continue_(&[less, count]),
                        |b| {
                            let more = b.binary_at(byte, Binary::Add, count, one);
                            b.continue_(&[less, more]);
                        },
                    );
                },
            );
        });
        b.ret(&odd);
    });
    program
}

#[test]
fn steps_counts_two_continues_carry_in_place() {
    let program = counted_odd();
    let image = code(&program);
    // dec zp; inx, then jmp back to the head
    assert!(image.contains(&0xC6), "the count down steps in its place");
    assert!(
        image.windows(2).any(|bytes| bytes == [0xE8, 0x4C]),
        "the count of odd steps steps in X"
    );
    assert_eq!(shared::status(&program), 100);
}

/// How many of `cases` the exclusive or of two byte sums, `(a + b) ^ (c +
/// d)`, gets wrong.
fn mixed_sums(cases: &[[u64; 4]]) -> Program {
    let byte = Class::fixed(8);
    let (mut program, main) = Program::new("main");
    let check = program.declare("mixed", &[byte, byte, byte, byte, byte], &[Class::Word]);
    program.define(check, |b, args| {
        let first = b.binary_at(byte, Binary::Add, args[0], args[1]);
        let second = b.binary_at(byte, Binary::Add, args[2], args[3]);
        let mixed = b.binary_at(byte, Binary::Xor, first, second);
        let equal = b.compare(Relation::Equal, mixed, args[4]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for case in cases {
            let [w, x, y, z] = *case;
            let expected = ((w + x) & 0xFF) ^ ((y + z) & 0xFF);
            let args: Vec<ValueId> = [w, x, y, z, expected]
                .into_iter()
                .map(|number| b.constant(byte, number))
                .collect();
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn starts_a_bitwise_operation_from_the_accumulator() {
    // lda first; eor second, where the second sum is still in A
    let reloaded = code(&mixed_sums(&[[1, 2, 3, 4], [5, 6, 7, 8]]))
        .windows(4)
        .any(|bytes| matches!(bytes, [0xA5, _, 0x45, _]));
    assert!(!reloaded, "the second sum is not loaded again");
    let program = mixed_sums(&[[1, 2, 3, 4], [200, 100, 255, 1], [0, 0, 0, 0]]);
    assert_eq!(shared::status(&program), 0);
}

/// How many of `cases` the chain `(a ^ b) ^ (c + d)`, its sum worked out
/// first, gets wrong.
fn chained_xor(cases: &[[u64; 4]]) -> Program {
    let byte = Class::fixed(8);
    let (mut program, main) = Program::new("main");
    let check = program.declare("chained", &[byte, byte, byte, byte, byte], &[Class::Word]);
    program.define(check, |b, args| {
        let low = b.binary_at(byte, Binary::Add, args[2], args[3]);
        let mixed = b.binary_at(byte, Binary::Xor, args[0], args[1]);
        let chained = b.binary_at(byte, Binary::Xor, mixed, low);
        let equal = b.compare(Relation::Equal, chained, args[4]);
        b.ret(&[equal]);
    });
    program.define(main, |b, _| {
        let mut passed = b.constant(Class::Word, 0);
        for case in cases {
            let [w, x, y, z] = *case;
            let expected = w ^ x ^ ((y + z) & 0xFF);
            let args: Vec<ValueId> = [w, x, y, z, expected]
                .into_iter()
                .map(|number| b.constant(byte, number))
                .collect();
            let equal = b.call_one(check, &args);
            passed = b.binary(Binary::Add, passed, equal);
        }
        let count = b.constant(Class::Word, u64::try_from(cases.len()).expect("a few"));
        let failures = b.binary(Binary::Sub, count, passed);
        b.ret(&[failures]);
    });
    program
}

#[test]
fn chains_two_exclusive_ors_from_the_accumulator() {
    // adc d; eor a; eor b: the sum is neither stored nor loaded
    let chained = code(&chained_xor(&[[1, 2, 3, 4], [5, 6, 7, 8]]))
        .windows(6)
        .any(|bytes| matches!(bytes, [0x65, _, 0x45, _, 0x45, _]));
    assert!(chained, "both exclusive ors follow the sum in A");
    let program = chained_xor(&[[1, 2, 3, 4], [0xF0, 0x0F, 0, 1], [0xAA, 0x55, 200, 100]]);
    assert_eq!(shared::status(&program), 0);
}

#[test]
fn frame_spanning_pages_keeps_every_value() {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let mut values = vec![b.binary(Binary::Add, one, one)];
        for _ in 2..700 {
            let last = values[values.len() - 1];
            values.push(b.binary(Binary::Add, last, one));
        }
        let total = values[1..].iter().fold(values[0], |total, &value| {
            b.binary(Binary::Add, total, value)
        });
        b.ret(&[total]);
    });
    // 2 to 700 add up to 245,349, whose low byte is 101.
    let Run {
        status,
        stderr: said,
        ..
    } = run_reporting(&program);
    assert_eq!(status, Some(101), "{said}");
}

#[test]
fn narrow_equality_skips_zero_high_bytes() {
    let code = code(&faun_machine::programs::arithmetic::widened_byte_average());
    assert!(
        code.windows(2).any(|bytes| matches!(bytes, [0xC5, _])),
        "the fixture should compare its byte result"
    );
    assert!(
        !code
            .windows(4)
            .any(|bytes| bytes == [0xA9, 0x00, 0xC9, 0x00]),
        "equal known high bytes need no comparison"
    );
}

#[test]
fn byte_arm_result_read_in_full() {
    let program = shared::read(
        "main!(host) -> (
           args = host.args!()
           n = args.size() * 4030 + 1
           bits = U64.wrap(n % 512).shift_left(n % 32)
           kept = if n % 32 < 23 then bits else bits.shift_right(32)
           host.println!(kept.to_nat().inspect())
           host.exit!(0)
         )",
    )
    .expect("a program");
    let prepared = TARGET
        .prepare(&program)
        .expect("this target must support the test program");
    assert_eq!(shared::execute(&prepared), (0, "223\n".to_owned()));
}

/// A sum halved where it is shifted reads its operands there, after the
/// sum itself is passed, so their stores stay until then.
#[test]
fn halved_sum_reads_operands_where_shifted() {
    let (mut program, main) = Program::new("main");
    let argument_count = faun_machine::programs::declare_argument_count(&mut program);
    let exit = TARGET.routines().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        let count = b.call_one(argument_count, &[]);
        let count = b.convert(Class::fixed(4), count);
        let operand = Class::fixed(5);
        let fifteen = b.constant(operand, 15);
        let left = b.binary_at(operand, Binary::Add, count, fifteen);
        let fourteen = b.constant(operand, 14);
        let right = b.binary_at(operand, Binary::Add, count, fourteen);
        let sum = b.binary_at(Class::fixed(6), Binary::Add, left, right);
        let halved = b.shift(Class::fixed(6), Direction::Down, sum, 1);
        let status = b.convert(Class::Word, halved);
        b.call(exit, &[status]);
    });
    // The one argument is the program's name: (16 + 15) / 2.
    assert_eq!(shared::status(&program), 15);
}

/// `count + left < count ⊕ right`, the right worked out last and so left
/// in A: the comparison reads A against the left sum's byte, with no load
/// of it over the right, and answers below, equal and above right. The one
/// argument is the program's name.
#[test]
fn compares_back_against_the_byte_in_a() {
    let (add, xor) = (Binary::Add, Binary::Xor);
    for (left, (by, right), status) in [(4, (add, 8), 1), (7, (xor, 9), 2), (8, (add, 4), 2)] {
        let (mut program, main) = Program::new("main");
        let argument_count = faun_machine::programs::declare_argument_count(&mut program);
        let exit = TARGET.routines().declare(&mut program, "exit!");
        program.define(main, |b, _| {
            let count = b.call_one(argument_count, &[]);
            let count = b.convert(Class::fixed(8), count);
            let byte = Class::fixed(8);
            let left = b.constant(byte, left);
            let left = b.binary_at(byte, Binary::Add, count, left);
            let right = b.constant(byte, right);
            let right = b.binary_at(byte, by, count, right);
            let below = b.compare(Relation::Less, left, right);
            let status = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let one = b.constant(Class::Word, 1);
                    b.yield_(&[one]);
                },
                |b| {
                    let two = b.constant(Class::Word, 2);
                    b.yield_(&[two]);
                },
            )[0];
            b.call(exit, &[status]);
        });
        let code = code(&program);
        assert!(
            code.windows(5)
                .any(|bytes| matches!(bytes, [0xC5, _, 0xF0, _, 0xB0] | [0xC5, _, 0x90, _, 0xF0])),
            "{left} < {right} should compare A with the left byte"
        );
        assert_eq!(shared::status(&program), status, "{left} < {right}");
    }
}

#[test]
fn byte_arm_result_in_pair_read_in_full() {
    use faun_machine::ir::Direction;
    let (mut program, main) = Program::new("main");
    let argument_count = faun_machine::programs::declare_argument_count(&mut program);
    let exit = TARGET.routines().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        let count = b.call_one(argument_count, &[]);
        let count = b.convert(Class::Word, count);
        let high = b.constant(Class::Word, 0xAB00);
        let wide = b.binary(Binary::Add, count, high);
        let zero = b.constant(Class::Word, 0);
        let none = b.compare(Relation::Equal, count, zero);
        let kept = b.if_(
            none,
            &[Class::Word],
            |b| b.yield_(&[wide]),
            |b| {
                let low = b.convert(Class::fixed(8), wide);
                b.yield_(&[low]);
            },
        )[0];
        let above = b.shift(Class::Word, Direction::Down, kept, 8);
        let status = b.binary(Binary::Add, above, kept);
        b.call(exit, &[status]);
    });
    assert_eq!(shared::status(&program), 1);
}

/// Choices, which preparation writes as short branches.
#[test]
fn runs_select_programs() {
    for (name, program, status) in faun_machine::programs::selects::narrow() {
        let refused = TARGET.accepts(&program).unwrap_err();
        assert!(refused.contains("chooses by a branch"), "{refused}");
        let prepared = TARGET.prepare(&program).expect("a program that chooses");
        assert_eq!(shared::execute(&prepared).0, i32::from(status), "{name}");
    }
}

#[test]
fn rejects_frame_slots() {
    let refused = TARGET
        .accepts(&faun_machine::programs::frames::lends_a_slot())
        .unwrap_err();
    assert!(refused.contains("`Op::Frame`"), "{refused}");
}

#[test]
fn rejects_values_wider_than_16_bits() {
    assert!(TARGET.accepts(&wide(4)).is_ok());
    let refused = TARGET.accepts(&wide(70_000)).unwrap_err();
    assert!(
        refused.contains("the constant 70000 does not fit in 16 bits"),
        "{refused}"
    );
    let refused = TARGET.accepts(&narrow(32)).unwrap_err();
    assert!(
        refused.contains("holds numbers of up to 16 bits, but this value needs 32 bits"),
        "{refused}"
    );
}

/// Nothing here pushes but `jsr`, so a program that calls nothing needs no
/// stack pointer.
#[test]
fn sets_stack_only_when_program_calls() {
    // ldx #$FF, txs.
    const SETS_IT: &[u8] = &[0xA2, 0xFF, 0x9A];
    let sets_stack = |program: &Program| {
        let image = TARGET
            .compile_machine_ir(program)
            .expect("scalar compilation");
        let code = 12 + crate::globals_offset(program) + program.globals().len();
        image[code..].starts_with(SETS_IT)
    };
    assert!(
        !sets_stack(&shared::read(shared::EXIT_ZERO).expect("a program")),
        "one that calls nothing"
    );
    assert!(
        sets_stack(&faun_machine::programs::calls_a_function()),
        "one that calls something"
    );
    // A hook is reached by `jsr`, so a program that writes calls something.
    assert!(
        sets_stack(&faun_machine::programs::hello_world()),
        "one that writes"
    );
}

#[test]
fn function_returns_every_result() {
    for params in [0, 1, 4] {
        for returns in 1..=4 {
            let program = faun_machine::programs::abi::function(params, returns);
            let Run {
                status,
                stderr: said,
                ..
            } = run_reporting(&program);
            assert_eq!(status, Some(0), "{params} -> {returns}: {said}");
        }
    }
}

/// `Y` reaches 255 bytes past a pointer; a field further on is read through
/// the pointer moved up a page.
#[test]
fn reads_past_the_first_page_of_a_pointer() {
    let (mut program, main) = Program::new("main");
    let mut bytes = vec![0; 600];
    bytes[255] = 1;
    bytes[300] = 20;
    bytes[556] = 40;
    let table = program.intern(&bytes);
    let start = program.declare("start", &[], &[Class::Address]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        b.ret(&[at]);
    });
    program.define(main, |b, _| {
        let at = b.call_one(start, &[]);
        let first = b.load(Width::Byte, at, Offset::Bytes(255));
        let second = b.load(Width::Byte, at, Offset::Bytes(300));
        let third = b.load(Width::Byte, at, Offset::Words(278));
        let sum = b.binary(Binary::Add, first, second);
        let sum = b.binary(Binary::Add, sum, third);
        b.ret(&[sum]);
    });
    let Run {
        status,
        stderr: said,
        ..
    } = run_reporting(&program);
    assert_eq!(status, Some(61), "{said}");
}

#[test]
fn returns_two_distinct_addresses() {
    let (mut program, main) = Program::new("main");
    let left = program.intern(&[19]);
    let right = program.intern(&[42]);
    let pair = program.declare("pair", &[], &[Class::Address; 2]);
    program.define(pair, |b, _| {
        let left = b.address_of(left);
        let right = b.address_of(right);
        b.ret(&[left, right]);
    });
    program.define(main, |b, _| {
        let pointers = b.call(pair, &[]);
        let left = b.load(Width::Byte, pointers[0], Offset::Bytes(0));
        let right = b.load(Width::Byte, pointers[1], Offset::Bytes(0));
        let sum = b.binary(Binary::Add, left, right);
        b.ret(&[sum]);
    });
    let Run {
        status,
        stderr: said,
        ..
    } = run_reporting(&program);
    assert_eq!(status, Some(61), "{said}");
}

/// A byte read through a pointer that `op` takes with a byte the call
/// gives, as `op(given, read)`. `whole` first adds 256 to the read byte, a
/// sum whose low byte is the byte itself, and takes `op(sum, given)`.
fn read_and_given(op: Binary, whole: bool, byte: u8, given: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[0, byte]);
    let start = program.declare("start", &[], &[Class::Address, Class::Word]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        let given = b.constant(Class::Word, given);
        b.ret(&[at, given]);
    });
    program.define(main, |b, _| {
        let started = b.call(start, &[]);
        let given = b.convert(Class::fixed(8), started[1]);
        let read = b.load_as(Width::Byte, started[0], Offset::Bytes(1), Class::fixed(8));
        let read = if whole {
            let above = Class::Bounded(barb::Bounds {
                low: 256,
                high: Some(511),
            });
            let high = b.constant(Class::fixed(9), 256);
            b.binary_at(above, Binary::Add, read, high)
        } else {
            read
        };
        let combined = if whole {
            b.binary_at(Class::fixed(9), op, read, given)
        } else {
            b.binary_at(Class::Word, op, given, read)
        };
        let low = b.convert(Class::fixed(8), combined);
        b.ret(&[low]);
    });
    program
}

#[test]
fn combines_a_byte_where_a_pointer_reaches_it() {
    // adc (pointer),y: the read byte is not loaded and stored first
    let program = read_and_given(Binary::Add, false, 40, 21);
    assert!(
        code(&program).contains(&0x71),
        "the sum reads the byte in memory"
    );
    assert_eq!(shared::status(&program), 61);
    for (op, expected) in [
        (Binary::Sub, 200 - 40),
        (Binary::And, 0xC8 & 0x28),
        (Binary::Xor, 0xC8 ^ 0x28),
    ] {
        assert_eq!(
            shared::status(&read_and_given(op, false, 40, 200)),
            expected
        );
    }
}

/// A difference that cannot borrow takes away the byte read where it lies,
/// `sbc (pointer),y`, as a subtraction does.
#[test]
fn takes_away_a_byte_where_a_pointer_reaches_it() {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[0, 40]);
    let start = program.declare("start", &[], &[Class::Address, Class::Word]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        let given = b.constant(Class::Word, 200);
        b.ret(&[at, given]);
    });
    program.define(main, |b, _| {
        let started = b.call(start, &[]);
        let given = b.convert(Class::fixed(8), started[1]);
        let read = b.load_as(Width::Byte, started[0], Offset::Bytes(1), Class::fixed(8));
        let above = Class::Bounded(barb::Bounds {
            low: 256,
            high: Some(511),
        });
        let high = b.constant(Class::fixed(9), 256);
        let given = b.binary_at(above, Binary::Add, given, high);
        let difference = b.binary_at(Class::fixed(9), Binary::Monus, given, read);
        let low = b.convert(Class::fixed(8), difference);
        b.ret(&[low]);
    });
    assert!(
        code(&program).contains(&0xF1),
        "the difference reads the byte in memory"
    );
    assert_eq!(shared::status(&program), 200 - 40);
}

/// A count clamped as `if 4 < n then 0 else n` is at most four where the
/// comparison fails, so it is narrowed to its range without a mask.
fn clamped(given: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let start = program.declare("start", &[], &[Class::Word]);
    program.define(start, |b, _| {
        let given = b.constant(Class::Word, given);
        b.ret(&[given]);
    });
    program.define(main, |b, _| {
        let n = b.call_one(start, &[]);
        let four = b.constant(Class::Word, 4);
        let over = b.compare(Relation::Less, four, n);
        let count = Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(4),
        });
        let clamped = b.if_(
            over,
            &[count],
            |b| {
                let zero = b.constant(count, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let narrowed = b.convert(count, n);
                b.yield_(&[narrowed]);
            },
        )[0];
        let doubled = b.binary_at(Class::fixed(8), Binary::Add, clamped, clamped);
        b.ret(&[doubled]);
    });
    program
}

#[test]
fn narrows_a_count_a_failed_comparison_bounds() {
    let program = clamped(3);
    assert!(
        !code(&program).windows(2).any(|bytes| bytes == [0x29, 0x07]),
        "the count needs no mask where `4 < n` fails"
    );
    assert_eq!(shared::status(&program), 6);
    assert_eq!(shared::status(&clamped(4)), 8);
    assert_eq!(shared::status(&clamped(300)), 0);
}

/// Two reads through one pointer, each read once by the same operation:
/// the first into `A`, the operation on the second where it lies.
fn both_read(op: Binary, width: Width, table: &[u8]) -> Program {
    both_read_at(op, width, table, 0)
}

/// As [`both_read`], `past` bytes into the table.
fn both_read_at(op: Binary, width: Width, table: &[u8], past: i32) -> Program {
    let (mut program, main) = Program::new("main");
    let table = program.intern(table);
    let start = program.declare("start", &[], &[Class::Address]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        b.ret(&[at]);
    });
    program.define(main, |b, _| {
        let at = b.call_one(start, &[]);
        let (class, second) = match width {
            Width::Byte => (Class::fixed(8), Offset::Bytes(past + 1)),
            _ => (Class::fixed(16), Offset::Bytes(past + 2)),
        };
        let first = b.load_as(width, at, Offset::Bytes(past), class);
        let second = b.load_as(width, at, second, class);
        let combined = b.binary_at(Class::Word, op, first, second);
        let high = b.shift(Class::Word, Direction::Down, combined, 8);
        let high = b.convert(Class::fixed(8), high);
        let low = b.convert(Class::fixed(8), combined);
        let folded = b.binary_at(Class::fixed(8), Binary::Xor, low, high);
        b.ret(&[folded]);
    });
    program
}

/// Whether `code` reads a byte through a pointer into `A` and applies
/// `applied`, another read through the same pointer, a few bytes on.
fn applies_where_both_lie(code: &[u8], applied: u8) -> bool {
    code.windows(7).any(|bytes| {
        bytes[0] == 0xB1
            && bytes[2..]
                .windows(2)
                .any(|pair| pair == [applied, bytes[1]])
    })
}

#[test]
fn combines_two_reads_where_both_lie() {
    // 0x1234 + 0xEDF0 = 0x0024, whose bytes give 0x24.
    let sum = both_read(Binary::Add, Width::Bits16, &[0x34, 0x12, 0xF0, 0xED]);
    assert!(
        applies_where_both_lie(&code(&sum), 0x71),
        "the sum reads both words where they lie"
    );
    assert_eq!(shared::status(&sum), 0x24);
    let xor = both_read(Binary::Xor, Width::Byte, &[0x0A, 0x14]);
    assert!(
        applies_where_both_lie(&code(&xor), 0x51),
        "the exclusive or reads both bytes where they lie"
    );
    assert_eq!(shared::status(&xor), 0x0A ^ 0x14);
    let or = both_read(Binary::Or, Width::Byte, &[0x0F, 0xF0]);
    assert_eq!(shared::status(&or), 0xFF);
    // Past the first page `Y` cannot reach either read, and reaching them
    // passes through `A`.
    let mut far = vec![0; 256];
    far.extend([0x34, 0x12, 0xF0, 0xED]);
    let far = both_read_at(Binary::Add, Width::Bits16, &far, 256);
    assert_eq!(shared::status(&far), 0x24);
}

/// `Y` holding a number one below or above the next index is stepped to
/// it, `iny` or `dey`, a byte shorter than loading it.
#[test]
fn steps_y_to_a_neighbouring_index() {
    let xor = both_read(Binary::Xor, Width::Byte, &[0x0A, 0x14]);
    let code = code(&xor);
    assert!(
        code.windows(4)
            .any(|bytes| bytes[0] == 0xB1 && bytes[2] == 0xC8 && bytes[3] == 0x51),
        "the second byte is reached with iny"
    );
    assert!(
        !code.windows(2).any(|bytes| bytes == [0xA0, 0x01]),
        "Y is not loaded with the index one past the one it holds"
    );
    assert_eq!(shared::status(&xor), 0x0A ^ 0x14);
}

/// A sum that adds 256 to a byte is that byte in its low eight bits, and no
/// instruction is written for it, so a byte it reads must still be loaded.
#[test]
fn loads_a_byte_a_whole_byte_sum_reads() {
    let program = read_and_given(Binary::Monus, true, 40, 21);
    assert_eq!(shared::status(&program), 40 + 256 - 21 - 256);
}

fn run_reporting(program: &Program) -> Run {
    let dir = std::env::temp_dir().join(format!(
        "faun-sim65-stack-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("a clock after the epoch")
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).expect("a directory to run in");
    let prepared = TARGET
        .prepare(program)
        .expect("this target must support the test program");
    let image = TARGET.emit(&prepared);
    let path = TARGET
        .write(&image, &dir.join("program"))
        .expect("somewhere to write it");
    let mut child = Command::new(RUNNER.expect("a simulator"))
        .arg(&path)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("a machine to run it");
    let started = Instant::now();
    while child.try_wait().expect("read simulator status").is_none() {
        if started.elapsed() > Duration::from_secs(10) {
            child.kill().expect("a machine to stop");
            panic!("the program hung");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().expect("a machine to finish");
    std::fs::remove_dir_all(&dir).expect("the scratch directory to go");
    let stdout = String::from_utf8(output.stdout).expect("what it wrote, as text");
    let stderr = String::from_utf8(output.stderr).expect("what it said, as text");
    Run {
        status: output.status.code(),
        stdout,
        stderr,
    }
}

#[derive(Debug)]
struct Run {
    status: Option<i32>,
    stdout: String,
    stderr: String,
}

fn assert_reports_stack_overflow(program: &Program) {
    let Run {
        status,
        stdout,
        stderr,
    } = run_reporting(program);
    assert_eq!(stdout, "");
    assert_eq!(stderr, "stack overflow\n");
    assert_eq!(status, Some(3));
}

fn define_countdown(program: &mut Program, kept: u64) -> FunctionId {
    let down = program.declare("down", &[Class::Word], &[Class::Word]);
    program.define(down, |b, params| {
        let n = params[0];
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, n, zero);
        let result = b.if_(
            done,
            &[Class::Word],
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let mut products = Vec::new();
                for step in 1..=kept {
                    let step = b.constant(Class::Word, step);
                    let product = b.binary(Binary::Mul, n, step);
                    products.push(product);
                }
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, n, one);
                let rest = b.call(down, &[less]);
                let mut total = rest[0];
                for product in products {
                    total = b.binary(Binary::Add, total, product);
                }
                b.yield_(&[total]);
            },
        );
        b.ret(&result);
    });
    down
}

#[test]
fn deep_recursion_reports_stack_overflow() {
    let program = shared::read(
        "import std {Succ}

         again : Nat -> Nat
         again(0) -> 0
         again(Succ(n)) -> again(n) * 3 % 7 + 1

         main!(host) -> (
           args = host.args!()
           host.println!(again(200 + args.size()).inspect())
           host.exit!(0)
         )",
    )
    .expect("a program");
    assert_reports_stack_overflow(&program);
}

/// Each call keeps two hundred values across the next. A hundred calls deep
/// is within what the hardware stack holds, but past the quarter of memory
/// that frames are kept beside a heap.
#[test]
fn frames_meeting_heap_report_stack_overflow() {
    let (mut program, main) = Program::new("main");
    let start = TARGET.routines().declare(&mut program, "heap_start");
    let down = define_countdown(&mut program, 200);
    program.define(main, |b, _| {
        b.call(start, &[]);
        let hundred = b.constant(Class::Word, 100);
        let result = b.call(down, &[hundred]);
        b.ret(&result);
    });
    assert_reports_stack_overflow(&program);
}

/// Without recursion the heap takes all the frames leave, and with deep
/// frames that recur it takes three quarters.
#[test]
fn heap_takes_what_frames_leave() {
    for (recursive, quarters) in [(false, 4), (true, 3)] {
        let (mut program, main) = Program::new("main");
        let bytes = TARGET.routines().declare(&mut program, "heap_bytes");
        let start = TARGET.routines().declare(&mut program, "heap_start");
        let down = define_countdown(&mut program, 200);
        program.define(main, |b, _| {
            b.call(start, &[]);
            if recursive {
                let two = b.constant(Class::Word, 2);
                b.call(down, &[two]);
            }
            let bytes = b.call_one(bytes, &[]);
            let pages = b.shift(Class::Word, Direction::Down, bytes, 8);
            b.ret(&[pages]);
        });
        // The frames' top is `$FD00`, and the image is loaded at `$0200`.
        let image = TARGET.compile_machine_ir(&program).expect("a program");
        let room = (0xFD00 - 0x0200 - image.len()) / 256;
        let expected = i32::try_from(room * quarters / 4).expect("a few pages");
        let pages = run_reporting(&program).status.expect("a status");
        assert!(
            (pages - expected).abs() <= 1,
            "{pages} pages, not {expected}"
        );
    }
}

/// Each call keeps two hundred values across the next, and data fills half
/// of memory, so the frames run out long before the hardware stack does.
#[test]
fn frames_reaching_image_report_stack_overflow() {
    let (mut program, main) = Program::new("main");
    let down = define_countdown(&mut program, 200);
    program.define(main, |b, _| {
        let filler = b.data(&vec![1; 0x7000]);
        let at = b.address_of(filler);
        let one = b.load(Width::Byte, at, Offset::Bytes(0));
        let hundred = b.constant(Class::Word, 100);
        let depth = b.binary(Binary::Add, hundred, one);
        let result = b.call(down, &[depth]);
        b.ret(&result);
    });
    assert_reports_stack_overflow(&program);
}

fn chain(links: u64, kept: u64, filler: usize) -> Program {
    let (mut program, main) = Program::new("main");
    let functions: Vec<FunctionId> = (0..links)
        .map(|at| program.declare(&format!("link{at}"), &[Class::Word], &[Class::Word]))
        .collect();
    for (at, &function) in functions.iter().enumerate() {
        let next = functions.get(at + 1).copied();
        program.define(function, |b, params| {
            let n = params[0];
            let Some(next) = next else {
                b.ret(&[n]);
                return;
            };
            let mut products = Vec::new();
            for step in 1..=kept {
                let step = b.constant(Class::Word, step);
                let product = b.binary(Binary::Mul, n, step);
                products.push(product);
            }
            let one = b.constant(Class::Word, 1);
            let more = b.binary(Binary::Add, n, one);
            let rest = b.call(next, &[more]);
            let mut total = rest[0];
            for product in products {
                total = b.binary(Binary::Add, total, product);
            }
            b.ret(&[total]);
        });
    }
    program.define(main, |b, _| {
        let filler = b.data(&vec![0; filler.max(1)]);
        let at = b.address_of(filler);
        let zero = b.load(Width::Byte, at, Offset::Bytes(0));
        let result = b.call(functions[0], &[zero]);
        b.ret(&result);
    });
    program
}

fn chain_result(links: u64, kept: u64) -> u16 {
    let each: u64 = (1..=kept).sum();
    let products: u64 = (0..links - 1).map(|at| at * each).sum();
    let result = (links - 1 + products) % 0x1_0000;
    u16::try_from(result).expect("a word")
}

#[test]
fn rejects_acyclic_calls_deeper_than_stack() {
    let refused = TARGET.prepare(&chain(140, 0, 0)).unwrap_err();
    assert_eq!(
        refused,
        "mos6502-sim65 supports 128 hardware return addresses, but calls from `main` to `link139` require 141"
    );
    let refused = TARGET.prepare(&chain(128, 0, 0)).unwrap_err();
    assert!(refused.contains("require 129"), "{refused}");
}

#[test]
fn runs_calls_at_full_stack_depth() {
    let Run {
        status,
        stdout,
        stderr,
    } = run_reporting(&chain(127, 0, 0));
    assert_eq!((stdout.as_str(), stderr.as_str()), ("", ""));
    let result = chain_result(127, 0);
    assert_eq!(status, Some(i32::from(result.to_le_bytes()[0])));
}

/// The first chain leaves less room than its frames take, and the second
/// leaves more.
#[test]
fn rejects_acyclic_frames_too_deep_for_memory() {
    const LINKS: u64 = 4;
    const KEPT: u64 = 60;
    let code = |filler: usize| {
        let image = TARGET
            .compile_machine_ir(&chain(LINKS, KEPT, filler))
            .expect("a chain that fits");
        image.len() - filler
    };
    // The frames' top is `$FD00`, and the image is loaded at `$0200`.
    let rest = code(1);
    let room = |left: usize| 0xFD00 - 0x0200 - rest - left;
    let refused = TARGET.prepare(&chain(LINKS, KEPT, room(100))).unwrap_err();
    assert!(
        refused.starts_with("mos6502-sim65 frames from `main` down to `link2` take "),
        "{refused}"
    );
    assert!(
        refused.contains("lie between the end of the image and the top of the frames"),
        "{refused}"
    );
    let Run {
        status,
        stdout,
        stderr,
    } = run_reporting(&chain(LINKS, KEPT, room(2000)));
    assert_eq!((stdout.as_str(), stderr.as_str()), ("", ""));
    let result = chain_result(LINKS, KEPT);
    assert_eq!(status, Some(i32::from(result.to_le_bytes()[0])));
}

/// Whether any code reaches a slot through the frame pointer.
fn reaches_through_frame_pointer(image: &[u8]) -> bool {
    // lda (FP),y and sta (FP),y.
    image
        .windows(2)
        .any(|pair| pair == [0xB1, crate::FP] || pair == [0x91, crate::FP])
}

/// A function that never calls itself keeps what a call outlives at a fixed
/// address in the zero page, past its callers' frames, while one that does,
/// or whose frame does not fit there, keeps it on the stack.
#[test]
fn fixes_frames_that_never_recur() {
    for (links, kept, fixed) in [(4, 4, true), (2, 80, false)] {
        let program = chain(links, kept, 0);
        let image = TARGET.compile_machine_ir(&program).expect("a chain");
        assert_eq!(
            reaches_through_frame_pointer(&image),
            !fixed,
            "{links} links keeping {kept}"
        );
        let Run {
            status,
            stdout,
            stderr,
        } = run_reporting(&program);
        assert_eq!((stdout.as_str(), stderr.as_str()), ("", ""));
        let result = chain_result(links, kept);
        assert_eq!(status, Some(i32::from(result.to_le_bytes()[0])));
    }
    let (mut program, main) = Program::new("main");
    let down = define_countdown(&mut program, 4);
    program.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let result = b.call(down, &[three]);
        b.ret(&result);
    });
    let image = TARGET.compile_machine_ir(&program).expect("a countdown");
    assert!(reaches_through_frame_pointer(&image), "a recursive call");
    // 3 + 2 + 1, times 1 + 2 + 3 + 4.
    assert_eq!(run_reporting(&program).status, Some(60));
}

/// A loop summing the bytes six turns read at each of `distances` past a
/// pointer that steps a byte a turn.
fn walked(distances: &[i32], yielded: bool) -> Program {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[9, 1, 2, 3, 4, 5, 6, 7]);
    let start = program.declare("start", &[], &[Class::Address]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        b.ret(&[at]);
    });
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let at = b.call(start, &[])[0];
        let pointer = b.convert(Class::Word, at);
        let initial = [pointer, b.constant(byte, 6), b.constant(Class::Word, 0)];
        let sum = b.loop_(&initial, &[Class::Word], |b, values| {
            let &[pointer, left, sum] = values else {
                unreachable!("the loop must carry three values")
            };
            let zero = b.constant(byte, 0);
            let done = b.compare(Relation::Equal, left, zero);
            // Yielded out of the test, as a fold's sum is, the loop is
            // tested at its head; broken out of, it is entered at the test.
            if yielded {
                let total = b.if_(
                    done,
                    &[Class::Word],
                    |b| b.yield_(&[sum]),
                    |b| walk_turn(b, [pointer, left, sum], distances),
                );
                b.break_(&total);
            } else {
                b.if_(
                    done,
                    &[],
                    |b| b.break_(&[sum]),
                    |b| walk_turn(b, [pointer, left, sum], distances),
                );
            }
        });
        let low = b.convert(Class::fixed(8), sum[0]);
        b.ret(&[low]);
    });
    program
}

/// One turn of [`walked`]: the bytes at `distances` added to the sum, a
/// turn fewer left, and the pointer a byte on.
fn walk_turn(b: &mut Builder, [pointer, left, sum]: [ValueId; 3], distances: &[i32]) {
    let byte = Class::fixed(8);
    let address = b.convert(Class::Address, pointer);
    let mut more = sum;
    for &distance in distances {
        let read = b.load_as(Width::Byte, address, Offset::Bytes(distance), byte);
        more = b.binary_at(Class::Word, Binary::Add, more, read);
    }
    let one = b.constant(byte, 1);
    let less = b.binary_at(byte, Binary::Sub, left, one);
    let step = b.constant(Class::Word, 1);
    let next = b.binary_at(Class::Word, Binary::Add, pointer, step);
    b.continue_(&[next, less, more]);
}

/// The code of the last loop: from the head a backward branch or jump
/// returns to up to that instruction. An operand can look like either, so
/// only one landing inside the image counts.
fn loop_code(program: &Program) -> Vec<u8> {
    /// What precedes the code in a sim65 image, which gives its address.
    const HEADER: usize = 12;
    let image = code(program);
    let origin = usize::from(u16::from_le_bytes([image[8], image[9]]));
    let (head, back) = image
        .windows(3)
        .enumerate()
        .rev()
        .find_map(|(at, bytes)| {
            let head = match *bytes {
                [0x4C, low, high] => {
                    let address = usize::from(u16::from_le_bytes([low, high]));
                    (address + HEADER).checked_sub(origin)?
                }
                [branch, back, _] if branch & 0x1F == 0x10 && back >= 0x80 => {
                    (at + 2).checked_sub(0x100 - usize::from(back))?
                }
                _ => return None,
            };
            (HEADER..at).contains(&head).then_some((head, at))
        })
        .expect("a loop's way back to its head");
    image[head..back].to_vec()
}

/// How many times `ldy #number` is written inside the loop.
fn turns_loading_y(program: &Program, number: u8) -> usize {
    loop_code(program)
        .windows(2)
        .filter(|bytes| *bytes == [0xA0, number])
        .count()
}

/// Every byte the loop reads is one past its pointer, so `Y` is loaded with
/// one before the loop and holds it through every turn.
#[test]
fn loads_y_before_a_loop_that_reads_one_distance_past_a_pointer() {
    let program = walked(&[1], true);
    assert_eq!(turns_loading_y(&program, 1), 0, "ldy #1 is before the loop");
    assert_eq!(shared::status(&program), 21);
}

/// Bytes at two distances past the pointer each need `Y` set each turn, so
/// neither is loaded before the loop: one is loaded, and two is a step past.
#[test]
fn loads_y_each_turn_for_reads_at_two_distances() {
    let program = walked(&[1, 2], true);
    assert_eq!(turns_loading_y(&program, 1), 1);
    assert_eq!(turns_loading_y(&program, 2), 0);
    assert!(loop_code(&program).contains(&0xC8), "iny steps one to two");
    assert_eq!(shared::status(&program), 21 + 27);
}

/// A loop entered at its test may run no turns, so `Y` is not loaded before
/// it, where a loop that runs none would pay for the load.
#[test]
fn loads_y_each_turn_in_a_loop_entered_at_its_test() {
    let program = walked(&[1], false);
    assert_eq!(turns_loading_y(&program, 1), 1);
    assert_eq!(shared::status(&program), 21);
}

/// A count down only tested and stepped is kept in `X` through the loop:
/// `dex` steps it, and nothing loads or steps it in its place.
#[test]
fn keeps_a_count_down_in_x() {
    let program = walked(&[1], true);
    let turn = loop_code(&program);
    assert!(turn.contains(&0xCA), "dex steps the count");
    // ldx #, ldx zp, dec zp
    for opcode in [0xA2, 0xA6, 0xC6] {
        assert!(!turn.contains(&opcode), "{opcode:#04x} in the loop");
    }
    assert_eq!(shared::status(&program), 21);
}

/// The sum of `turns` down to one: the count is added to the sum, so it
/// stays in its place.
fn summed_counts(turns: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let start = [b.constant(byte, turns), b.constant(byte, 0)];
        let sum = b.loop_(&start, &[byte], |b, values| {
            let &[left, sum] = values else {
                unreachable!("the loop must carry two values")
            };
            let zero = b.constant(byte, 0);
            let done = b.compare(Relation::Equal, left, zero);
            let total = b.if_(
                done,
                &[byte],
                |b| b.yield_(&[sum]),
                |b| {
                    let one = b.constant(byte, 1);
                    let more = b.binary_at(byte, Binary::Add, sum, left);
                    let less = b.binary_at(byte, Binary::Sub, left, one);
                    b.continue_(&[less, more]);
                },
            );
            b.break_(&total);
        });
        b.ret(&sum);
    });
    program
}

#[test]
fn keeps_a_count_read_by_a_sum_in_its_place() {
    let program = summed_counts(10);
    let turn = loop_code(&program);
    // dex, inx, dec zp
    assert!(
        !turn.contains(&0xCA) && !turn.contains(&0xE8),
        "nothing steps X"
    );
    assert!(turn.contains(&0xC6), "the count steps in its place");
    assert_eq!(shared::status(&program), 55);
}

/// How many bytes of the table are left once `target` is found, from the
/// one found on, or 255 where none is `target`: the loop breaks out with
/// its count before the count runs out.
fn searched(target: u64) -> Program {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[9, 1, 2, 3, 4, 5, 6, 7]);
    let start = program.declare("start", &[], &[Class::Address]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        b.ret(&[at]);
    });
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let at = b.call(start, &[])[0];
        let pointer = b.convert(Class::Word, at);
        let initial = [pointer, b.constant(byte, 8)];
        let left = b.loop_(&initial, &[byte], |b, values| {
            let &[pointer, left] = values else {
                unreachable!("the loop must carry two values")
            };
            let zero = b.constant(byte, 0);
            let done = b.compare(Relation::Equal, left, zero);
            b.if_(
                done,
                &[],
                |b| {
                    let none = b.constant(byte, 0xFF);
                    b.break_(&[none]);
                },
                |b| search_turn(b, [pointer, left], target),
            );
        });
        b.ret(&left);
    });
    program
}

/// One turn of [`searched`]: out with the count where the byte the pointer
/// reaches is `target`, and on a byte otherwise.
fn search_turn(b: &mut Builder, [pointer, left]: [ValueId; 2], target: u64) {
    let byte = Class::fixed(8);
    let address = b.convert(Class::Address, pointer);
    let read = b.load_as(Width::Byte, address, Offset::Bytes(0), byte);
    let wanted = b.constant(byte, target);
    let found = b.compare(Relation::Equal, read, wanted);
    b.if_(
        found,
        &[],
        |b| b.break_(&[left]),
        |b| {
            let one = b.constant(byte, 1);
            let less = b.binary_at(byte, Binary::Sub, left, one);
            let step = b.constant(Class::Word, 1);
            let next = b.binary_at(Class::Word, Binary::Add, pointer, step);
            b.continue_(&[next, less]);
        },
    );
}

/// A break with the count stores it from `X` first, so what follows the
/// loop reads it in its place.
#[test]
fn breaks_out_with_a_count_kept_in_x() {
    let found = searched(3);
    assert!(code(&found).contains(&0xCA), "dex steps the count");
    // stx zp
    assert!(code(&found).contains(&0x86), "stx gives the count back");
    assert_eq!(shared::status(&found), 5);
    assert_eq!(shared::status(&searched(0x42)), 0xFF);
}

/// What a turn of [`indexed`] does besides adding the byte its index
/// reaches to the sum.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Beside {
    Nothing,
    /// Adds the index itself to the sum.
    SumsIndex,
    /// Stores the sum through the index.
    Stores,
    /// Adds the byte the pointer itself reaches, which `Y` would reach too.
    ReadsFixed,
    /// Multiplies the sum by the turns left.
    Multiplies,
    /// Adds a byte a function returns.
    Calls,
    /// Breaks out with the sum once the byte read is 4.
    BreaksWithSum,
    /// Breaks out with the index once the byte read is 4.
    BreaksWithIndex,
    /// Reads the byte only while the index is below 5, and zero after.
    Bounded,
    /// Adds whether the index is below 5, a comparison held as a value.
    AddsBelow,
}

/// A loop over six bytes of a table, the byte one past the pointer at an
/// index stepped by one a turn: the sum of the bytes, or what `beside`
/// makes of it. As in a fold over a list, the count is tested after the
/// turn steps it, so the index stays an index.
fn indexed(beside: Beside) -> Program {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[9, 1, 2, 3, 4, 5, 6, 7]);
    let start = program.declare("start", &[], &[Class::Address]);
    program.define(start, |b, _| {
        let at = b.address_of(table);
        b.ret(&[at]);
    });
    let first = program.declare("first", &[], &[Class::fixed(8)]);
    program.define(first, |b, _| {
        let at = b.address_of(table);
        let read = b.load_as(Width::Byte, at, Offset::Bytes(0), Class::fixed(8));
        b.ret(&[read]);
    });
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let pointer = b.call(start, &[])[0];
        let initial = [
            b.constant(byte, 0),
            b.constant(byte, 6),
            b.constant(byte, 0),
        ];
        let sum = b.loop_(&initial, &[byte], |b, values| {
            let &[index, left, sum] = values else {
                unreachable!("the loop must carry three values")
            };
            index_turn(b, [pointer, index, left, sum], first, beside);
        });
        b.ret(&sum);
    });
    program
}

/// The byte a turn of [`indexed`] reads through its index: only while the
/// index is below 5 where `beside` bounds it.
fn index_read(b: &mut Builder, address: ValueId, index: ValueId, beside: Beside) -> ValueId {
    let byte = Class::fixed(8);
    if beside != Beside::Bounded {
        return b.load_as(Width::Byte, address, Offset::Bytes(1), byte);
    }
    let five = b.constant(byte, 5);
    let below = b.compare(Relation::Less, index, five);
    b.if_(
        below,
        &[byte],
        |b| {
            let read = b.load_as(Width::Byte, address, Offset::Bytes(1), byte);
            b.yield_(&[read]);
        },
        |b| {
            let zero = b.constant(byte, 0);
            b.yield_(&[zero]);
        },
    )[0]
}

/// One turn of [`indexed`].
fn index_turn(
    b: &mut Builder,
    [pointer, index, left, sum]: [ValueId; 4],
    first: FunctionId,
    beside: Beside,
) {
    let byte = Class::fixed(8);
    let base = b.convert(Class::Word, pointer);
    let reached = b.binary_at(Class::Word, Binary::Add, base, index);
    let address = b.convert(Class::Address, reached);
    let read = index_read(b, address, index, beside);
    let mut more = b.binary_at(byte, Binary::Add, sum, read);
    match beside {
        Beside::SumsIndex => more = b.binary_at(byte, Binary::Add, more, index),
        Beside::Stores => b.store(Width::Byte, address, Offset::Bytes(1), more),
        Beside::ReadsFixed => {
            let fixed = b.load_as(Width::Byte, pointer, Offset::Bytes(0), byte);
            more = b.binary_at(byte, Binary::Add, more, fixed);
        }
        Beside::Multiplies => more = b.binary_at(byte, Binary::Mul, more, left),
        Beside::Calls => {
            let fixed = b.call(first, &[])[0];
            more = b.binary_at(byte, Binary::Add, more, fixed);
        }
        Beside::AddsBelow => {
            let five = b.constant(byte, 5);
            let below = b.compare(Relation::Less, index, five);
            let counted = b.convert(byte, below);
            more = b.binary_at(byte, Binary::Add, more, counted);
        }
        Beside::Nothing | Beside::Bounded | Beside::BreaksWithSum | Beside::BreaksWithIndex => {}
    }
    index_out(b, [index, left, more, read], beside);
}

/// Where a turn of [`indexed`] goes: out once the byte read is 4 where
/// `beside` breaks out early, and to the step otherwise.
fn index_out(b: &mut Builder, [index, left, more, read]: [ValueId; 4], beside: Beside) {
    if !matches!(beside, Beside::BreaksWithSum | Beside::BreaksWithIndex) {
        return index_step(b, [index, left, more], beside);
    }
    let four = b.constant(Class::fixed(8), 4);
    let found = b.compare(Relation::Equal, read, four);
    let out = if beside == Beside::BreaksWithSum {
        more
    } else {
        index
    };
    b.if_(
        found,
        &[],
        |b| b.break_(&[out]),
        |b| index_step(b, [index, left, more], beside),
    );
}

/// The end of a turn of [`indexed`]: out once no turns are left, and on
/// with the index one on otherwise.
fn index_step(b: &mut Builder, [index, left, more]: [ValueId; 3], beside: Beside) {
    let byte = Class::fixed(8);
    let one = b.constant(byte, 1);
    let next = b.binary_at(byte, Binary::Add, index, one);
    let less = b.binary_at(byte, Binary::Sub, left, one);
    let zero = b.constant(byte, 0);
    let done = b.compare(Relation::Equal, less, zero);
    b.if_(
        done,
        &[],
        |b| {
            let out = if beside == Beside::BreaksWithIndex {
                b.constant(byte, 0xFF)
            } else {
                more
            };
            b.break_(&[out]);
        },
        |b| b.continue_(&[next, less, more]),
    );
}

/// An index read only to reach bytes through a pointer and stepped by one
/// is kept in `Y` through the loop: `iny` steps it, and nothing loads or
/// steps it in its place.
#[test]
fn keeps_an_index_in_y() {
    let program = indexed(Beside::Nothing);
    let turn = loop_code(&program);
    assert!(turn.contains(&0xC8), "iny steps the index");
    // ldy zp, ldy #, inc zp
    for opcode in [0xA4, 0xA0, 0xE6] {
        assert!(!turn.contains(&opcode), "{opcode:#04x} in the loop");
    }
    assert_eq!(shared::status(&program), 21);
}

/// Each way a loop may read its index or `Y` but to reach a byte through
/// it keeps the index in its place, stepped there.
#[test]
fn keeps_an_index_read_otherwise_in_its_place() {
    for (beside, status) in [
        (Beside::SumsIndex, 36),
        (Beside::Stores, 21),
        (Beside::ReadsFixed, 75),
        (Beside::Multiplies, 48),
        (Beside::Calls, 75),
        (Beside::AddsBelow, 26),
    ] {
        let program = indexed(beside);
        let turn = loop_code(&program);
        assert!(!turn.contains(&0xC8), "nothing steps Y");
        assert!(turn.contains(&0xE6), "the index steps in its place");
        assert_eq!(shared::status(&program), status);
    }
}

/// An index compared where only a branch reads the comparison, as a bounds
/// check does, is compared in `Y`: `cpy` reads it there.
#[test]
fn compares_an_index_kept_in_y() {
    let program = indexed(Beside::Bounded);
    let turn = loop_code(&program);
    assert!(turn.contains(&0xC8), "iny steps the index");
    // cpy #5
    assert!(
        turn.windows(2).any(|bytes| bytes == [0xC0, 5]),
        "cpy compares the index"
    );
    assert_eq!(shared::status(&program), 15);
}

/// A break with the sum leaves `Y` holding the index, which nothing reads
/// after the loop, so it is never stored.
#[test]
fn breaks_out_early_beside_an_index_kept_in_y() {
    let program = indexed(Beside::BreaksWithSum);
    assert!(loop_code(&program).contains(&0xC8), "iny steps the index");
    // sty zp
    assert!(!code(&program).contains(&0x84), "nothing stores Y");
    assert_eq!(shared::status(&program), 10);
}

/// A break with the index stores it from `Y` first, so what follows the
/// loop reads it in its place.
#[test]
fn breaks_out_with_an_index_kept_in_y() {
    let program = indexed(Beside::BreaksWithIndex);
    assert!(loop_code(&program).contains(&0xC8), "iny steps the index");
    assert!(code(&program).contains(&0x84), "sty gives the index back");
    assert_eq!(shared::status(&program), 3);
}
