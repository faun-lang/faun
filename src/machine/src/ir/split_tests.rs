//! Splitting keeps what a program answers: each instruction on numbers wider
//! than the word answers the same run a word at a time as it does whole.

use super::{BufferSlice, WordWidth};
use num_bigint::BigUint;

use super::evaluate::{self, RejectHost};
use super::{Binary, Builder, Class, Direction, FunctionId, Op, Program, Relation, ValueId, split};
use crate::ir::test_support::{self, BUFFERS, CELLS};

/// A program whose entry answers zero, and a function `test` taking and
/// answering `params` and `results`, whose body `body` writes.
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

/// How many words a target of `word_bits` holds `class` in.
fn words_of(class: Class, word_bits: u16) -> usize {
    class
        .width()
        .filter(|&bits| bits > word_bits)
        .map_or(1, |bits| usize::from(bits.div_ceil(word_bits)))
}

/// Each of `values`, at `classes`, as the words a split program takes it in.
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

/// A split program's answers, each wide one put back together.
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

pub(super) struct Signature<'a> {
    pub(super) params: &'a [Class],
    pub(super) results: &'a [Class],
}

/// That `test` answers the same for every one of `cases`, whole and split,
/// at every narrow word.
pub(super) fn same(
    p: &Program,
    test: FunctionId,
    Signature { params, results }: Signature<'_>,
    cases: &[Vec<BigUint>],
) {
    for word_bits in [16, 32] {
        let split = split(p, word_bits, word_bits);
        super::validate(&split).unwrap_or_else(|error| panic!("{word_bits}: {error}"));
        let word = BigUint::from(1u8) << usize::from(word_bits);
        for case in cases {
            // Whole, where every fixed width is one number; a word it
            // answers is then what a narrower word holds of it.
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
}

/// Numbers to try, below `2^bits`: the edges and some that are not.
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

/// A sum, a difference, a monus and a product: each wide, each answering
/// what it does whole, where it fits.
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
            // A difference is asked only of what is at least as large.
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

/// A quotient and a remainder of two, three and four words: by divisors
/// fitting half a word, which is short division, by ones fitting a 16-bit
/// word, which is long division, and by wider ones, which go through a
/// natural; by zero as a word's quotient is.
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

/// Every number within two of a word boundary, and of a divisor's multiple
/// there, as `x` and `d` for each divisor.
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

/// Divisors either side of half a word and of a word, 16 bits and 32, each
/// held in as few bits as it fits.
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

/// A dividend whose top word is below every divisor is divided from the
/// word under it, with no division of words.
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

/// A divisor held in a word, converted to the dividend's width as lowering
/// does: the quotient at that width, and the remainder there and at a word,
/// with no natural made on a 16-bit word.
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

/// What divides of `test` split at 16 bits: words, and naturals.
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

/// Wider than a word on both sides, a division whose high words are all
/// zero divides the low words, by zero as a word does, and otherwise goes
/// through a natural.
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

/// By a divisor of a word or less, a dividend of several words whose high
/// words are clear is divided as its low word alone: one division of a
/// word where short division takes one for each half word.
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

/// A divisor known to set a word above its lowest never takes the low
/// words' division.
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

/// A number wider than a word reaches a word only through a conversion,
/// which says the bits above it go: splitting does not pass a low word for
/// one that validation would have rejected.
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

/// The same number converted to a word is its low word.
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
        // What a shift answers holds what it shifts.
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

/// Read at a wider class, a number is itself; at a narrower one, what that
/// class holds of it; as a word, its lowest word's worth.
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

/// Read at a fixed width, a natural is what that width holds of it, whether
/// the width is a whole number of words or not, and read back it is that.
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

/// The arms of the branches at the top of `test`'s body, split at a word of
/// 32 bits holding `widest` whole, converting small naturals by their low
/// word where `quick`.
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

/// A natural read as a number wider than a word, and read back, is its
/// lowest word alone where it is small, whether the number is split into
/// words or held whole: neither arm for it multiplies or divides.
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

/// A natural read at a width one word holds is that word, without a test.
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

/// Where code is scarce, a natural is converted to and from a wide number
/// through the natural's arithmetic, with no test for a small one, and
/// answers the same.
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

/// Wide state iterates a loop, through an `if` and a call, and into a
/// cell and a buffer and back out, as it does whole.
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

/// A function taking a `wide` number and a count, iterating a loop with
/// it, through an `if` and a call, into a cell and a buffer and out.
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
        // Into a cell beside a word, and a buffer, and back.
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

/// Down from `count`, halving `x` where the count is odd and doubling a
/// quarter of it by a call to `twice` where not, all at `wide`.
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

/// A routine answering one 64-bit number, in as many words as `words`.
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

/// A routine answering a number wider than the word answers it as words,
/// the least significant first, and its declaration says so; what it is
/// passed is not split. A program adding one to what it answered answers
/// the same whole and split.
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

/// A program whose `test` answers one more than `clock!`, which answers
/// a number of `wide`: the program, the routine, and `test`.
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

/// What a routine was passed, word by word, and answering zero.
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

/// A routine passed a number wider than the word is passed it as words,
/// the least significant first, after what it is passed before it, and its
/// declaration says so.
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

/// A list whose elements are wider than a word is split though every value
/// put in it fits a word, so no layout holds a leaf wider than its word.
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

/// A target holding 64 bits whole splits no such number, but converts one
/// to and from a natural a word at a time, since a natural is made of words.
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

/// A number held whole made from a natural and only ever read as a byte is
/// the natural's byte: none of its words is made. Read whole as well, it is.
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

/// A product that takes more products of words than the target writes out
/// comes from one routine, however many there are. Two 32-bit numbers take
/// four, and a target without a limit writes out every product.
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
