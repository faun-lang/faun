//! Tests that splitting a program keeps its results. Each test runs
//! instructions on numbers wider than the word, both whole and split into
//! words.

use super::{BufferSlice, WordWidth};
use num_bigint::BigUint;

use super::evaluate::{self, RejectHost};
use super::{Binary, Builder, Class, Direction, FunctionId, Op, Program, Relation, ValueId, split};
use crate::ir::test_support::{self, BUFFERS, CELLS};

/// Returns a program with a function `test` of the given signature, whose body
/// `body` writes. The entry just returns zero.
pub(super) fn program(
    params: &[Class],
    results: &[Class],
    body: impl FnOnce(&mut Builder, &[ValueId]) -> Vec<ValueId>,
) -> (Program, FunctionId) {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let test = p.declare("test", params, results);
    p.define(test, |b, args| {
        let result = body(b, args);
        b.ret(&result);
    });
    super::validate(&p).unwrap();
    (p, test)
}

pub(super) fn run(p: &Program, test: FunctionId, args: &[BigUint], word_bits: u16) -> Vec<BigUint> {
    let evaluation = evaluate::evaluate(
        p,
        test,
        args,
        evaluate::Config {
            word_bits,
            fuel: 10_000_000,
            ..evaluate::Config::default()
        },
        &mut RejectHost,
    )
    .expect("an evaluation");
    evaluation
        .returned()
        .expect("evaluation must return a result")
        .to_vec()
}

/// Returns the number of words that hold a value of `class` on a target of
/// `word_bits`.
fn words_of(class: Class, word_bits: u16) -> usize {
    class
        .width()
        .filter(|&bits| bits > word_bits)
        .map_or(1, |bits| usize::from(bits.div_ceil(word_bits)))
}

/// Splits each argument into the words that the split program takes.
fn split_args(values: &[BigUint], classes: &[Class], word_bits: u16) -> Vec<BigUint> {
    let mask = (BigUint::from(1u8) << usize::from(word_bits)) - 1u8;
    values
        .iter()
        .zip(classes)
        .flat_map(|(value, &class)| match class {
            Class::Natural => vec![value.clone()],
            _ => (0..words_of(class, word_bits))
                .map(|at| (value >> (at * usize::from(word_bits))) & &mask)
                .collect(),
        })
        .collect()
}

/// Joins the words that a split program returns back into numbers.
fn joined(words: &[BigUint], classes: &[Class], word_bits: u16) -> Vec<BigUint> {
    let mut at = 0;
    classes
        .iter()
        .map(|&class| {
            let n = words_of(class, word_bits);
            let whole = words[at..at + n]
                .iter()
                .rev()
                .fold(BigUint::default(), |value, word| {
                    (value << usize::from(word_bits)) + word
                });
            at += n;
            whole
        })
        .collect()
}

#[derive(Clone, Copy)]
pub(super) struct Signature<'a> {
    pub(super) params: &'a [Class],
    pub(super) results: &'a [Class],
}

/// Checks that `test` returns the same results for each of `cases` before and
/// after its numbers are split into words of 16 bits, and of 32.
pub(super) fn same(
    p: &Program,
    test: FunctionId,
    signature: Signature<'_>,
    cases: &[Vec<BigUint>],
) {
    for word_bits in [16, 32] {
        same_at(word_bits, p, test, signature, cases);
    }
}

/// [`same`] for words of one size.
pub(super) fn same_at(
    word_bits: u16,
    p: &Program,
    test: FunctionId,
    Signature { params, results }: Signature<'_>,
    cases: &[Vec<BigUint>],
) {
    let split = split(p, word_bits, word_bits);
    super::validate(&split).unwrap_or_else(|error| panic!("{word_bits}: {error}"));
    let word = BigUint::from(1u8) << usize::from(word_bits);
    for case in cases {
        // The unsplit program runs with words of 64 bits. A word it returns
        // is cut to the narrower size before comparing.
        let whole: Vec<_> = run(p, test, case, 64)
            .into_iter()
            .zip(results)
            .map(|(value, &class)| {
                if class == Class::Word {
                    value % &word
                } else {
                    value
                }
            })
            .collect();
        let args = split_args(case, params, word_bits);
        let words = run(&split, test, &args, word_bits);
        assert_eq!(
            joined(&words, results, word_bits),
            whole,
            "{word_bits} bits, {case:?}"
        );
    }
}

/// Returns numbers below `2^bits` to test with: the edge cases and a few
/// others.
fn numbers(bits: u16, seed: u64) -> Vec<BigUint> {
    let top = (BigUint::from(1u8) << usize::from(bits)) - 1u8;
    let mut state = seed;
    let mut picked = vec![
        BigUint::default(),
        BigUint::from(1u8),
        BigUint::from(0xffffu32),
        BigUint::from(0x1_0000u32),
        top.clone(),
    ];
    for _ in 0..6 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        picked.push(BigUint::from(state) % (&top + 1u8));
    }
    picked.retain(|n| n <= &top);
    picked
}

pub(super) fn pairs(left: u16, right: u16) -> Vec<(BigUint, BigUint)> {
    let xs = numbers(left, 7);
    let ys = numbers(right, 11);
    xs.iter()
        .flat_map(|x| ys.iter().map(move |y| (x.clone(), y.clone())))
        .collect()
}

#[test]
fn preserves_arithmetic_after_word_splitting() {
    let (a, c) = (Class::fixed(40), Class::fixed(24));
    for (op, result) in [
        (Binary::Add, Class::fixed(41)),
        (Binary::Sub, Class::fixed(40)),
        (Binary::Monus, Class::fixed(40)),
        (Binary::Mul, Class::fixed(64)),
    ] {
        let (p, test) = program(&[a, c], &[result], |b, args| {
            vec![b.binary_at(result, op, args[0], args[1])]
        });
        let cases: Vec<_> = pairs(40, 24)
            .into_iter()
            // `Sub` is only used if the result isn't negative.
            .filter(|(x, y)| op != Binary::Sub || x >= y)
            .map(|(x, y)| vec![x, y])
            .collect();
        same(
            &p,
            test,
            Signature {
                params: &[a, c],
                results: &[result],
            },
            &cases,
        );
    }
}

/// Dividends have two, three or four 16-bit words. A divisor that fits in half
/// a word uses short division, one that fits in a 16-bit word uses long
/// division, and a wider one goes through a natural.
///
/// Dividing by zero gives the same as it does for a word.
#[test]
fn preserves_division_after_word_splitting() {
    let divisors = [7, 8, 12, 16, 24, 32, 40].map(Class::fixed);
    for a in [24, 48, 64].map(Class::fixed) {
        for divisor in divisors
            .into_iter()
            .filter(|divisor| divisor.fits(a, WordWidth::NARROWEST))
        {
            for op in [Binary::Div, Binary::Mod] {
                let (p, test) = program(&[a, divisor], &[a], |b, args| {
                    vec![b.binary_at(a, op, args[0], args[1])]
                });
                let cases: Vec<_> = pairs(a.width().unwrap(), divisor.width().unwrap())
                    .into_iter()
                    .map(|(x, y)| vec![x, y])
                    .collect();
                let signature = Signature {
                    params: &[a, divisor],
                    results: &[a],
                };
                same(&p, test, signature, &cases);
            }
        }
    }
}

/// Returns pairs of a dividend and a divisor, for every dividend within two of
/// a word boundary or of the last multiple of the divisor before it.
fn boundary_cases(divisors: &[u64]) -> Vec<Vec<BigUint>> {
    let near =
        |middle: u64| (middle.saturating_sub(2)..=middle.saturating_add(2)).map(BigUint::from);
    let mut cases = Vec::new();
    for &d in divisors {
        for boundary in [1u64 << 16, 1 << 32, 1 << 48, u64::MAX] {
            let multiple = boundary - boundary % d.max(1);
            for x in near(boundary).chain(near(multiple)) {
                cases.push(vec![x, BigUint::from(d)]);
            }
        }
    }
    cases
}

/// The divisors are on both sides of half a word and of a whole word, for words
/// of 16 and 32 bits. Each has the narrowest class that it fits.
#[test]
fn divides_across_word_boundaries_after_word_splitting() {
    let a = Class::fixed(64);
    for (bits, divisors) in [
        (8, &[0, 1, 2, 3, 10, 255][..]),
        (16, &[256, 257, 1000, 32768, 65521, 65535]),
        (
            32,
            &[65536, 65537, 2_147_483_648, 4_294_967_291, 4_294_967_295],
        ),
        (33, &[4_294_967_296, 4_294_967_297]),
    ] {
        let divisor = Class::fixed(bits);
        let cases = boundary_cases(divisors);
        for op in [Binary::Div, Binary::Mod] {
            let (p, test) = program(&[a, divisor], &[a], |b, args| {
                vec![b.binary_at(a, op, args[0], args[1])]
            });
            let signature = Signature {
                params: &[a, divisor],
                results: &[a],
            };
            same(&p, test, signature, &cases);
        }
    }
}

/// If the top word of the dividend is always less than the divisor, the
/// division starts at the next word and needs no division instruction.
#[test]
fn starts_below_top_word_smaller_than_divisor() {
    let bounded = |low, high| {
        Class::Bounded(barb::Bounds {
            low,
            high: Some(high),
        })
    };
    let (a, divisor) = (bounded(0, 2_096_756), bounded(65521, 65535));
    let cases: Vec<_> = [0u32, 1, 65520, 65521, 65535, 65536, 131_042, 2_096_756]
        .into_iter()
        .flat_map(|x| [65521u32, 65535].map(|d| vec![BigUint::from(x), BigUint::from(d)]))
        .collect();
    for op in [Binary::Div, Binary::Mod] {
        let (p, test) = program(&[a, divisor], &[a], |b, args| {
            vec![b.binary_at(a, op, args[0], args[1])]
        });
        let signature = Signature {
            params: &[a, divisor],
            results: &[a],
        };
        same(&p, test, signature, &cases);
        let split = split(&p, 16, 16);
        let body = split.function(test).body().unwrap();
        let divides = |op: &Op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Div | Binary::Mod,
                    ..
                }
            )
        };
        assert!(!split.every(body).any(divides));
    }
}

/// Lowering converts a divisor of one word to the width of the dividend. The
/// quotient has that width, and the remainder has it or is a word. On a 16-bit
/// word, neither may go through a natural.
#[test]
fn divides_by_converted_word_after_word_splitting() {
    for a in [24, 40, 64].map(Class::fixed) {
        for (op, result) in [
            (Binary::Div, a),
            (Binary::Mod, a),
            (Binary::Mod, Class::Word),
        ] {
            let (p, test) = program(&[a, Class::Word], &[result], |b, args| {
                let divisor = b.convert(a, args[1]);
                vec![b.binary_at(result, op, args[0], divisor)]
            });
            let cases: Vec<_> = pairs(a.width().unwrap(), 16)
                .into_iter()
                .map(|(x, y)| vec![x, y])
                .collect();
            let signature = Signature {
                params: &[a, Class::Word],
                results: &[result],
            };
            same(&p, test, signature, &cases);
            let natural = |class: &Class| *class == Class::Natural;
            assert!(!split(&p, 16, 16).classes.iter().any(natural));
        }
    }
}

/// Counts the divisions in `test` after splitting it at 16 bits. Returns those
/// on words, then those on naturals.
fn divisions(p: &Program, test: FunctionId) -> (usize, usize) {
    let split = split(p, 16, 16);
    let body = split.function(test).body().unwrap();
    let of = |class: Class| {
        split
            .every(body)
            .filter(|op| {
                matches!(op, Op::Binary { op: Binary::Div | Binary::Mod, left, .. }
                    if split.class(*left) == class)
            })
            .count()
    };
    (of(Class::Word), of(Class::Natural))
}

/// Both sides are wider than a word. If their high words are all zero, the low
/// words are divided, with the usual result for a divisor of zero. Otherwise
/// the division goes through a natural.
#[test]
fn divides_low_words_where_high_words_are_zero() {
    let (a, divisor) = (Class::fixed(64), Class::fixed(40));
    let mut cases: Vec<_> = pairs(64, 40).into_iter().map(|(x, y)| vec![x, y]).collect();
    for x in [0u32, 7, 65535] {
        for y in [0u32, 1, 3, 65535] {
            cases.push(vec![BigUint::from(x), BigUint::from(y)]);
        }
    }
    for op in [Binary::Div, Binary::Mod] {
        let (p, test) = program(&[a, divisor], &[a], |b, args| {
            vec![b.binary_at(a, op, args[0], args[1])]
        });
        let signature = Signature {
            params: &[a, divisor],
            results: &[a],
        };
        same(&p, test, signature, &cases);
        let (words, naturals) = divisions(&p, test);
        assert!(words == 1 && naturals > 0);
    }
}

/// If the high words of the dividend are zero and the divisor fits in a word,
/// the low word is divided by itself. That is one division, and short division
/// takes one for each half word.
#[test]
fn divides_low_word_alone_by_a_word_where_high_words_are_clear() {
    let a = Class::fixed(32);
    for divisor in [8, 16].map(Class::fixed) {
        for op in [Binary::Div, Binary::Mod] {
            let (p, test) = program(&[a, divisor], &[a], |b, args| {
                vec![b.binary_at(a, op, args[0], args[1])]
            });
            let split = split(&p, 16, 16);
            let body = split.function(test).body().unwrap();
            let alone = split.every(body).any(|op| matches!(op, Op::If { .. }));
            assert!(alone, "{divisor:?} {op:?}");
        }
    }
}

/// This divisor is always wider than a word, so the division of low words is
/// left out.
#[test]
fn divides_through_natural_by_divisor_past_a_word() {
    let a = Class::fixed(64);
    let divisor = Class::Bounded(barb::Bounds {
        low: 100_000,
        high: Some(100_000),
    });
    let cases: Vec<_> = [0u64, 99_999, 100_000, 1 << 40, u64::MAX]
        .into_iter()
        .map(|x| vec![BigUint::from(x), BigUint::from(100_000u32)])
        .collect();
    for op in [Binary::Div, Binary::Mod] {
        let (p, test) = program(&[a, divisor], &[a], |b, args| {
            vec![b.binary_at(a, op, args[0], args[1])]
        });
        let signature = Signature {
            params: &[a, divisor],
            results: &[a],
        };
        same(&p, test, signature, &cases);
        let (words, naturals) = divisions(&p, test);
        assert!(words == 0 && naturals > 0);
    }
}

/// A number wider than a word must be converted before it is used as a word. If
/// the conversion is missing, splitting reports it and doesn't silently pass
/// the low word.
#[test]
#[should_panic(expected = "a number wider than a word goes where one word does")]
fn passes_no_low_word_unconverted() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let wide = b.constant(Class::fixed(33), 1 << 32);
        b.ret(&[wide]);
    });
    let _ = split(&p, 16, 16);
}

/// With a conversion, the same number becomes its low word.
#[test]
fn passes_low_word_converted() {
    let (p, test) = program(&[Class::fixed(33)], &[Class::Word], |b, args| {
        vec![b.convert(Class::Word, args[0])]
    });
    let cases: Vec<_> = pairs(33, 1).into_iter().map(|(x, _)| vec![x]).collect();
    let signature = Signature {
        params: &[Class::fixed(33)],
        results: &[Class::Word],
    };
    same(&p, test, signature, &cases);
}

#[test]
fn preserves_ordering_after_word_splitting() {
    let (a, c) = (Class::fixed(40), Class::fixed(36));
    for relation in [Relation::Equal, Relation::Less] {
        let (p, test) = program(&[a, c], &[Class::Word], |b, args| {
            vec![b.compare(relation, args[0], args[1])]
        });
        let mut cases: Vec<_> = pairs(40, 36).into_iter().map(|(x, y)| vec![x, y]).collect();
        cases.extend(numbers(36, 3).into_iter().map(|x| vec![x.clone(), x]));
        same(
            &p,
            test,
            Signature {
                params: &[a, c],
                results: &[Class::Word],
            },
            &cases,
        );
    }
}

#[test]
fn preserves_shifts_after_word_splitting() {
    let a = Class::fixed(40);
    for (direction, by, result) in [
        (Direction::Up, 3, Class::fixed(43)),
        (Direction::Up, 16, Class::fixed(56)),
        (Direction::Up, 21, Class::fixed(61)),
        (Direction::Down, 5, a),
        (Direction::Down, 32, a),
        (Direction::Down, 17, a),
    ] {
        let (p, test) = program(&[a], &[result], |b, args| {
            vec![b.shift(result, direction, args[0], by)]
        });
        let cases: Vec<_> = numbers(40, 5).into_iter().map(|x| vec![x]).collect();
        same(
            &p,
            test,
            Signature {
                params: &[a],
                results: &[result],
            },
            &cases,
        );
    }
}

/// A wider class keeps the number. A narrower one keeps the low bits that fit,
/// and `Word` keeps the lowest word.
#[test]
fn preserves_conversions_after_word_splitting() {
    let a = Class::fixed(40);
    for result in [
        Class::fixed(60),
        Class::fixed(20),
        Class::fixed(36),
        Class::Word,
        Class::fixed(8),
    ] {
        let (p, test) = program(&[a], &[result], |b, args| vec![b.convert(result, args[0])]);
        let cases: Vec<_> = numbers(40, 13).into_iter().map(|x| vec![x]).collect();
        same(
            &p,
            test,
            Signature {
                params: &[a],
                results: &[result],
            },
            &cases,
        );
    }
}

/// Converting a natural to a fixed width keeps the low bits that fit, for
/// widths that are whole words and for others. Converting the result back gives
/// that number.
#[test]
fn reads_natural_at_fixed_widths_after_word_splitting() {
    let naturals: Vec<BigUint> = [
        BigUint::default(),
        BigUint::from(1u8),
        BigUint::from(0xffff_ffffu32),
        BigUint::from(13_648_691_821_763u64).pow(3),
        BigUint::from(3u8).pow(100),
    ]
    .into_iter()
    .chain([9, 14, 15, 16, 17, 30, 31, 33, 64].map(|bits| (BigUint::from(1u8) << bits) - 1u8))
    .chain([14, 30].map(|bits| BigUint::from(1u8) << bits))
    .collect();
    for bits in [9, 15, 17, 24, 31, 32, 33, 40, 47, 48, 49, 63, 64] {
        let class = Class::fixed(bits);
        let results = [class, Class::Natural];
        let (p, test) = program(&[Class::Natural], &results, |b, args| {
            let read = b.convert(class, args[0]);
            vec![read, b.convert(Class::Natural, read)]
        });
        let cases: Vec<_> = naturals.iter().map(|n| vec![n.clone()]).collect();
        same(
            &p,
            test,
            Signature {
                params: &[Class::Natural],
                results: &results,
            },
            &cases,
        );
    }
}

/// Splits `p` for a 32-bit word on a target that holds up to `widest` bits
/// whole. Returns the result and the first arm of each branch at the top of
/// `test`.
///
/// With `quick`, small naturals are converted by their low word.
fn small_arms(
    p: &Program,
    test: FunctionId,
    widest: u16,
    quick: bool,
) -> (Program, Vec<super::RegionId>) {
    let split = super::split_owned(p.clone(), 32, widest, quick, None);
    let body = split.function(test).body().unwrap();
    let arms = split
        .walk(body)
        .filter_map(|(op, _)| match op {
            Op::If { then_region, .. } => Some(*then_region),
            _ => None,
        })
        .collect();
    (split, arms)
}

/// A small natural is converted to a wide number and back through its lowest
/// word. The arms that do so contain no multiplication or division, whether the
/// number is split or held whole.
#[test]
fn converts_small_natural_by_its_low_word() {
    let wide = Class::fixed(64);
    let (p, test) = program(&[Class::Natural], &[Class::Natural], |b, args| {
        let read = b.convert(wide, args[0]);
        vec![b.convert(Class::Natural, read)]
    });
    for widest in [32, 64] {
        let (split, arms) = small_arms(&p, test, widest, true);
        assert_eq!(arms.len(), 2, "{widest}");
        for arm in arms {
            let products = split.every(arm).any(|op| {
                matches!(
                    op,
                    Op::Binary {
                        op: Binary::Mul | Binary::Div,
                        ..
                    }
                )
            });
            assert!(!products, "{widest}");
        }
    }
}

/// A natural converted to a width that one word holds becomes that word,
/// without a test for its size.
#[test]
fn converts_natural_within_a_word_without_a_test() {
    let narrow = Class::fixed(32);
    let (p, test) = program(&[Class::Natural], &[Class::Natural], |b, args| {
        let read = b.convert(narrow, args[0]);
        vec![b.convert(Class::Natural, read)]
    });
    let (_, arms) = small_arms(&p, test, 64, true);
    assert!(arms.is_empty());
}

/// A target with little room for code leaves out the test for a small natural.
/// The conversions always use arithmetic on naturals, and give the same result.
#[test]
fn converts_natural_without_a_test_where_code_is_scarce() {
    let wide = Class::fixed(64);
    let (p, test) = program(&[Class::Natural], &[Class::Natural], |b, args| {
        let read = b.convert(wide, args[0]);
        vec![b.convert(Class::Natural, read)]
    });
    for widest in [32, 64] {
        let (split, arms) = small_arms(&p, test, widest, false);
        assert!(arms.is_empty(), "{widest}");
        for n in [
            0u64,
            5,
            (1 << 30) - 1,
            1 << 30,
            u64::from(u32::MAX) + 7,
            u64::MAX,
        ] {
            let n = BigUint::from(n);
            assert_eq!(
                run(&split, test, std::slice::from_ref(&n), 32),
                [n],
                "{widest}"
            );
        }
    }
}

/// Passes a wide number around a loop, through an `if` and a call, and in and
/// out of a cell and a buffer.
#[test]
fn passes_split_values_through_regions_calls_and_fields() {
    let wide = Class::fixed(48);
    let (p, test) = crossing(wide);
    let cases: Vec<_> = numbers(48, 17)
        .into_iter()
        .flat_map(|x| [0u8, 1, 5, 8].map(|n| vec![x.clone(), BigUint::from(n)]))
        .collect();
    same(
        &p,
        test,
        Signature {
            params: &[wide, Class::Word],
            results: &[wide, wide],
        },
        &cases,
    );
}

/// A function that takes a wide number and a count. It passes the number around
/// a loop with an `if` and a call, and then through a cell and a buffer.
fn crossing(wide: Class) -> (Program, FunctionId) {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let twice = p.declare("twice", &[wide], &[wide]);
    p.define(twice, |b, args| {
        let doubled = b.binary_at(wide, Binary::Add, args[0], args[0]);
        b.ret(&[doubled]);
    });
    let test = p.declare("test", &[wide, Class::Word], &[wide, wide]);
    p.define(test, |b, args| {
        let looped = halving(b, [args[0], args[1]], wide, twice);
        // Store the number in a cell beside a word, then in a buffer, and read
        // it back each time.
        let shape = b.shape(&[Class::Word, wide]);
        let seven = b.constant(Class::Word, 7);
        let cell = b.cell(CELLS, 1, shape, &[seven, looped]);
        let value = b.cell_field(wide, shape, cell, 1);
        let elements = b.shape(&[wide]);
        let empty = b.buffer_empty(BUFFERS, elements);
        let none = b.constant(Class::Word, 0);
        let pushed = b.buffer_push(BufferSlice::new(empty, none, none), elements, &[value]);
        let read = b.buffer_field(wide, elements, pushed.into(), 0);
        let constant = b.constant(wide, 0x1234_5678_9abc);
        b.ret(&[read, constant]);
    });
    super::validate(&p).unwrap();
    (p, test)
}

/// Counts down from `count`, changing `x` in each round. If the count is odd,
/// `x` is halved. Otherwise a quarter of it is doubled by a call to `twice`.
fn halving(b: &mut Builder, start: [ValueId; 2], wide: Class, twice: FunctionId) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    b.loop_(&start, &[wide], |b, state| {
        let [x, n] = [state[0], state[1]];
        let done = b.compare(Relation::Equal, n, zero);
        b.if_(done, &[], |b| b.break_(&[x]), |b| b.yield_(&[]));
        let two = b.constant(Class::Word, 2);
        let odd = b.binary(Binary::Mod, n, two);
        let next = b.if_(
            odd,
            &[wide],
            |b| {
                let half = b.shift(wide, Direction::Down, x, 1);
                b.yield_(&[half]);
            },
            |b| {
                let small = b.shift(wide, Direction::Down, x, 2);
                let doubled = b.call_one(twice, &[small]);
                b.yield_(&[doubled]);
            },
        )[0];
        let one = b.constant(Class::Word, 1);
        let n = b.binary(Binary::Sub, n, one);
        b.continue_(&[next, n]);
    })[0]
}

/// A host whose routine returns one 64-bit number as `words` words.
struct ReturnHost {
    value: u64,
    words: usize,
    word_bits: u16,
}

impl evaluate::Host for ReturnHost {
    fn call(
        &mut self,
        name: &str,
        _: &[BigUint],
        _: &mut evaluate::Memory<'_>,
    ) -> Result<evaluate::HostResult, evaluate::Error> {
        assert_eq!(name, "clock!");
        let mask = (1u128 << self.word_bits) - 1;
        Ok(evaluate::HostResult::Return(
            (0..self.words)
                .map(|at| {
                    BigUint::from(
                        (u128::from(self.value) >> (at * usize::from(self.word_bits))) & mask,
                    )
                })
                .collect(),
        ))
    }
}

/// An external routine that returns a number wider than a word returns it as
/// several words, the least significant first. Its declaration must say so, and
/// its arguments stay as they are.
#[test]
fn returns_wide_external_result_as_words() {
    let wide = Class::fixed(64);
    let (p, routine, main) = one_after_the_clock(wide);
    let value = 0x0123_4567_89ab_cdef;
    let whole = run_with(
        &p,
        main,
        64,
        &mut ReturnHost {
            value,
            words: 1,
            word_bits: 64,
        },
    );
    assert_eq!(whole, vec![BigUint::from(value + 1)]);
    for word_bits in [16, 32] {
        let split = split(&p, word_bits, word_bits);
        super::validate(&split).unwrap_or_else(|error| panic!("{word_bits}: {error}"));
        let declared = split.function(routine);
        assert_eq!(split.signature(declared.params), &[Class::Word]);
        let words = usize::from(64 / word_bits);
        assert_eq!(
            split.signature(declared.returns.classes()),
            vec![Class::Word; words]
        );
        let returned = run_with(
            &split,
            main,
            word_bits,
            &mut ReturnHost {
                value,
                words,
                word_bits,
            },
        );
        assert_eq!(
            joined(&returned, &[wide], word_bits),
            whole,
            "{word_bits} bits"
        );
    }
}

/// Returns a program whose `test` adds one to the result of `clock!`, a number
/// of class `wide`. Also returns the IDs of `clock!` and `test`.
fn one_after_the_clock(wide: Class) -> (Program, FunctionId, FunctionId) {
    let (mut p, entry) = test_support::program("main");
    p.define(entry, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let routine = p.external("clock!", &[Class::Word], super::Returns::Values(&[wide]));
    let test = p.declare("test", &[], &[wide]);
    p.define(test, |b, _| {
        let id = b.constant(Class::Word, 1);
        let time = b.call_one(routine, &[id]);
        let one = b.constant(wide, 1);
        let later = b.binary(Binary::Add, time, one);
        b.ret(&[later]);
    });
    super::validate(&p).unwrap();
    (p, routine, test)
}

fn run_with(
    p: &Program,
    entry: FunctionId,
    word_bits: u16,
    host: &mut impl evaluate::Host,
) -> Vec<BigUint> {
    evaluate::evaluate(
        p,
        entry,
        &[],
        evaluate::Config {
            word_bits,
            fuel: 10_000_000,
            ..evaluate::Config::default()
        },
        host,
    )
    .expect("an evaluation")
    .returned()
    .expect("evaluation must return a result")
    .to_vec()
}

/// Records the arguments of a routine and returns zero.
#[derive(Default)]
struct ArgumentHost(Vec<BigUint>);

impl evaluate::Host for ArgumentHost {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        _: &mut evaluate::Memory<'_>,
    ) -> Result<evaluate::HostResult, evaluate::Error> {
        assert_eq!(name, "sleep!");
        self.0 = args.to_vec();
        Ok(evaluate::HostResult::Return(vec![BigUint::default()]))
    }
}

/// A number wider than a word is passed to an external routine as several
/// words, the least significant first. They come after the arguments before it,
/// and the routine's declaration must say so.
#[test]
fn passes_wide_external_argument_as_words() {
    let wide = Class::fixed(64);
    let deadline = 0x0123_4567_89ab_cdef_u64;
    let (mut p, entry) = test_support::program("main");
    p.define(entry, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let routine = p.external(
        "sleep!",
        &[Class::Word, wide],
        super::Returns::Values(&[Class::Word]),
    );
    let test = p.declare("test", &[], &[Class::Word]);
    p.define(test, |b, _| {
        let id = b.constant(Class::Word, 1);
        let at = b.constant(wide, deadline);
        let result = b.call_one(routine, &[id, at]);
        b.ret(&[result]);
    });
    super::validate(&p).unwrap();
    for word_bits in [16, 32] {
        let split = split(&p, word_bits, word_bits);
        super::validate(&split).unwrap_or_else(|error| panic!("{word_bits}: {error}"));
        let words = usize::from(64 / word_bits);
        let declared = split.function(routine);
        assert_eq!(
            split.signature(declared.params),
            vec![Class::Word; 1 + words]
        );
        let mut captured = ArgumentHost::default();
        run_with(&split, test, word_bits, &mut captured);
        let expected = split_args(
            &[BigUint::from(1u8), BigUint::from(deadline)],
            &[Class::Word, wide],
            word_bits,
        );
        assert_eq!(captured.0, expected, "{word_bits} bits");
    }
}

/// The elements of this list have a class wider than a word, but every value
/// stored in it fits in a word. The list must still be split, because a layout
/// can't hold a leaf wider than its word.
#[test]
fn splits_shape_wider_than_a_word_of_narrow_values() {
    let (p, _) = program(&[], &[Class::Word], |b, _| {
        let elements = b.shape(&[Class::fixed(31)]);
        let empty = b.buffer_empty(BUFFERS, elements);
        let none = b.constant(Class::Word, 0);
        let thirteen = b.constant(Class::fixed(4), 13);
        let [_, len] = b.buffer_push(BufferSlice::new(empty, none, none), elements, &[thirteen]);
        vec![len]
    });
    let leaves = |p: &Program| {
        let pushed = p
            .functions()
            .iter()
            .filter_map(super::Function::body)
            .flat_map(|body| p.every(body))
            .find_map(|op| match *op {
                Op::BufferPush { shape, .. } => Some(shape),
                _ => None,
            })
            .expect("a push");
        p.shaped(pushed).to_vec()
    };
    assert_eq!(leaves(&split(&p, 16, 16)), [Class::Word; 2]);
    assert_eq!(leaves(&split(&p, 32, 32)), [Class::fixed(31)]);
}

/// A target that holds 64-bit numbers whole doesn't split them. It still
/// converts one to and from a natural word by word, because naturals are made
/// of words.
#[test]
fn converts_number_held_whole_through_words() {
    let wide = Class::fixed(64);
    let (p, test) = program(
        &[wide, Class::Natural],
        &[Class::Natural, wide, wide],
        |b, args| {
            let natural = b.convert(Class::Natural, args[0]);
            let sum = b.binary(Binary::Add, natural, args[1]);
            let square = b.binary(Binary::Mul, args[1], args[1]);
            let modulus = b.natural(&(BigUint::from(1u8) << 64usize));
            let kept = b.binary(Binary::Mod, square, modulus);
            let back = b.convert(wide, kept);
            let one = b.constant(wide, 1);
            let next = b.binary(Binary::Add, args[0], one);
            vec![sum, back, next]
        },
    );
    let split = split(&p, 32, 64);
    super::validate(&split).unwrap();
    let held = |class: Class| class.width() == Some(64);
    assert_eq!(
        split.signature.iter().filter(|&&class| held(class)).count(),
        3
    );
    let big = BigUint::from(u64::MAX - 6);
    let cases = [
        [BigUint::from(0u8), BigUint::from(3u8)],
        [
            BigUint::from(0xFFFF_FFFFu32),
            BigUint::from(0x1_0000_0001u64),
        ],
        [big, (BigUint::from(1u8) << 70usize) + 5u8],
    ];
    for case in cases {
        assert_eq!(run(&split, test, &case, 32), run(&p, test, &case, 64));
    }
}

/// A number converted from a natural and only read as a byte is converted
/// straight to a byte. If the whole number is read too, all of its words are
/// made.
#[test]
fn reads_byte_of_natural_without_its_words() {
    let wide = Class::fixed(64);
    let byte = Class::fixed(8);
    let built = |whole_too: bool| {
        let results = if whole_too {
            vec![byte, wide]
        } else {
            vec![byte]
        };
        program(&[Class::Natural], &results, |b, args| {
            let number = b.convert(wide, args[0]);
            let low = b.convert(byte, number);
            if whole_too {
                vec![low, number]
            } else {
                vec![low]
            }
        })
    };
    let shifts = |p: &Program| {
        p.functions()
            .iter()
            .filter_map(super::Function::body)
            .flat_map(|body| p.every(body))
            .filter(|op| matches!(op, Op::Shift { .. }))
            .count()
    };
    let case = [(BigUint::from(1u8) << 40usize) + 0x1234u32];
    for whole_too in [false, true] {
        let (p, test) = built(whole_too);
        let split = split(&p, 32, 64);
        super::validate(&split).unwrap();
        assert_eq!(shifts(&split) > 0, whole_too);
        assert_eq!(run(&split, test, &case, 32), run(&p, test, &case, 64));
    }
}

/// A target can limit how many products of words are written out for one
/// multiplication. A multiplication that needs more calls a routine, and the
/// program has only one such routine.
///
/// Multiplying two 32-bit numbers takes four products of 16-bit words. Without
/// a limit, all are written out.
#[test]
fn multiplies_in_one_routine_beyond_what_is_written_out() {
    let (wide, half) = (Class::fixed(64), Class::fixed(32));
    let powers = |products: usize| {
        program(&[half, half], &[wide], |b, args| {
            let [x, y] = [args[0], args[1]].map(|v| b.convert(wide, v));
            let first = b.binary(Binary::Mul, x, y);
            let last = (1..products).fold(first, |power, _| b.binary(Binary::Mul, power, first));
            vec![last]
        })
    };
    let routines_and_calls = |products: usize, written: Option<usize>| {
        let (p, test) = powers(products);
        let split = super::split_owned(p.clone(), 16, 16, false, written);
        super::validate(&split).unwrap();
        for x in numbers(32, 5) {
            let args = [x.clone(), BigUint::from(0x9e37_79b9u32) ^ &x];
            let given = split_args(&args, &[half, half], 16);
            let answered = joined(&run(&split, test, &given, 16), &[wide], 16);
            assert_eq!(answered, run(&p, test, &args, 64), "{args:?}");
        }
        let body = split.function(test).body().unwrap();
        let calls = split
            .walk_within(body)
            .filter(|(op, _)| matches!(op, Op::Call { .. }))
            .count();
        (split.functions().len() - p.functions().len(), calls)
    };
    assert_eq!(routines_and_calls(1, Some(4)), (0, 0));
    assert_eq!(routines_and_calls(2, Some(4)), (1, 1));
    assert_eq!(routines_and_calls(3, Some(4)), (1, 2));
    assert_eq!(routines_and_calls(4, Some(4)), (1, 3));
    assert_eq!(routines_and_calls(4, None), (0, 0));
}
