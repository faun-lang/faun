use barb::float::Format;
use num_bigint::BigUint;

use super::signed_words::signed_words;
use super::test_support::returned;
use super::{
    Binary, Builder, Class, Direction, FunctionId, Op, Program, Relation, ValueId, prune, validate,
};

const TAG: Class = Class::fixed(1);
const NAT: Class = Class::Natural;
const FLOAT: Class = Class::fixed(64);

/// A tag and the natural after it.
type Integer = [ValueId; 2];

/// Writes `value` as a tag and a natural whose values the compiler can't see.
fn opaque(b: &mut Builder, value: i128) -> Integer {
    let tag = b.constant(TAG, u64::from(value < 0));
    let magnitude = if value < 0 { !value } else { value };
    let magnitude = b.natural(&BigUint::try_from(magnitude).unwrap());
    let held = b.loop_(&[tag, magnitude], &[TAG, NAT], |b, held| {
        b.break_(&[held[0], held[1]]);
    });
    [held[0], held[1]]
}

fn opaque_float(b: &mut Builder, value: f64) -> ValueId {
    let held = b.constant(FLOAT, value.to_bits());
    b.loop_(&[held], &[FLOAT], |b, held| b.break_(&[held[0]]))[0]
}

fn is_zero(b: &mut Builder, value: ValueId) -> ValueId {
    let zero = b.constant(b.class(value), 0);
    b.compare(Relation::Equal, value, zero)
}

fn plus(b: &mut Builder, value: ValueId, more: u64) -> ValueId {
    let more = b.constant(NAT, more);
    b.binary(Binary::Add, value, more)
}

fn either(
    b: &mut Builder,
    condition: ValueId,
    then: impl FnOnce(&mut Builder) -> Integer,
    otherwise: impl FnOnce(&mut Builder) -> Integer,
) -> Integer {
    let both = b.if_(
        condition,
        &[TAG, NAT],
        |b| {
            let answer = then(b);
            b.yield_(&answer);
        },
        |b| {
            let answer = otherwise(b);
            b.yield_(&answer);
        },
    );
    [both[0], both[1]]
}

fn tagged(b: &mut Builder, tag: u64, magnitude: ValueId) -> Integer {
    [b.constant(TAG, tag), magnitude]
}

fn difference(b: &mut Builder, more: ValueId, less: ValueId) -> Integer {
    let below = b.binary(Binary::Monus, less, more);
    let is_positive = is_zero(b, below);
    either(
        b,
        is_positive,
        |b| {
            let above = b.binary(Binary::Monus, more, less);
            tagged(b, 0, above)
        },
        |b| {
            let one = b.constant(NAT, 1);
            let below = b.binary(Binary::Sub, below, one);
            tagged(b, 1, below)
        },
    )
}

/// Writes the sum in the same form as `Int.add`.
fn sum(b: &mut Builder, [x_tag, x]: Integer, [y_tag, y]: Integer) -> Integer {
    let positive = is_zero(b, x_tag);
    either(
        b,
        positive,
        |b| {
            let positive = is_zero(b, y_tag);
            either(
                b,
                positive,
                |b| {
                    let sum = b.binary(Binary::Add, x, y);
                    tagged(b, 0, sum)
                },
                |b| {
                    let less = plus(b, y, 1);
                    difference(b, x, less)
                },
            )
        },
        |b| {
            let positive = is_zero(b, y_tag);
            either(
                b,
                positive,
                |b| {
                    let less = plus(b, x, 1);
                    difference(b, y, less)
                },
                |b| {
                    let sum = b.binary(Binary::Add, x, y);
                    let sum = plus(b, sum, 1);
                    tagged(b, 1, sum)
                },
            )
        },
    )
}

fn distance(b: &mut Builder, [tag, x]: Integer, k: ValueId) -> ValueId {
    let positive = is_zero(b, tag);
    b.if_(
        positive,
        &[NAT],
        |b| {
            let below = b.binary(Binary::Monus, k, x);
            let is_above = is_zero(b, below);
            let distance = b.if_(
                is_above,
                &[NAT],
                |b| {
                    let above = b.binary(Binary::Monus, x, k);
                    b.yield_(&[above]);
                },
                |b| b.yield_(&[below]),
            );
            b.yield_(&distance);
        },
        |b| {
            let next = plus(b, x, 1);
            let distance = b.binary(Binary::Add, next, k);
            b.yield_(&[distance]);
        },
    )[0]
}

fn sign_bit(b: &mut Builder, float: ValueId) -> ValueId {
    let sign = b.shift(FLOAT, Direction::Down, float, 63);
    let sign = b.convert(TAG, sign);
    let one = b.constant(TAG, 1);
    b.compare(Relation::Equal, sign, one)
}

/// Writes the integer part of `float` without its sign, or 7 if it is too large
/// for the instruction.
fn whole_size(b: &mut Builder, float: ValueId) -> ValueId {
    let size = b.convert(Class::fixed(63), float);
    let limit = b.constant(Class::fixed(63), Format::Binary64.power_of_two(63));
    let fits = b.compare(Relation::Less, size, limit);
    b.if_(
        fits,
        &[NAT],
        |b| {
            let whole = b.truncate(Format::Binary64, size);
            let whole = b.convert(NAT, whole);
            b.yield_(&[whole]);
        },
        |b| {
            let seven = b.constant(NAT, 7);
            b.yield_(&[seven]);
        },
    )[0]
}

fn whole(b: &mut Builder, float: ValueId) -> Integer {
    let field = b.shift(FLOAT, Direction::Down, float, 52);
    let field = b.convert(Class::fixed(12), field);
    let field = b.convert(Class::fixed(11), field);
    let most = b.constant(Class::fixed(11), 2047);
    let is_exceptional = b.compare(Relation::Equal, field, most);
    either(
        b,
        is_exceptional,
        |b| {
            let zero = b.constant(NAT, 0);
            tagged(b, 0, zero)
        },
        |b| {
            let size = whole_size(b, float);
            let is_negative = sign_bit(b, float);
            either(
                b,
                is_negative,
                |b| {
                    let zero = b.constant(NAT, 0);
                    difference(b, zero, size)
                },
                |b| tagged(b, 0, size),
            )
        },
    )
}

fn program(
    classes: &[Class],
    build: impl FnOnce(&mut Builder) -> Vec<ValueId>,
) -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    let function = p.declare("built", &[], classes);
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let read = b.call(function, &[]).into_iter().fold(zero, |sum, value| {
            let word = b.convert(Class::Word, value);
            b.binary(Binary::Add, sum, word)
        });
        b.ret(&[read]);
    });
    p.define(function, |b, _| {
        let values = build(b);
        b.ret(&values);
    });
    validate(&p).unwrap();
    (p, function)
}

/// Runs the pass and checks that the program returns the same values.
fn in_words((p, built): &(Program, FunctionId)) -> Program {
    let written = prune(signed_words(p).expect("every arm is one sum"));
    validate(&written).unwrap();
    assert_eq!(returned(&written, *built), returned(p, *built));
    written
}

fn tests(p: &Program) -> usize {
    p.ops
        .iter()
        .filter(|op| matches!(op, Op::If { .. }))
        .count()
}

const EDGES: [i128; 13] = [
    0,
    1,
    -1,
    17,
    -4000,
    (1 << 58) - 1,
    1 << 58,
    -(1 << 58),
    -(1 << 58) - 1,
    1 << 64,
    -(1 << 64),
    1 << 100,
    -(1 << 100),
];

#[test]
fn adds_integers_on_both_sides_of_the_limit() {
    for (left, right) in EDGES.iter().flat_map(|x| EDGES.map(|y| (*x, y))) {
        let p = program(&[TAG, NAT], |b| {
            let (x, y) = (opaque(b, left), opaque(b, right));
            sum(b, x, y).to_vec()
        });
        let expected = left + right;
        let magnitude = if expected < 0 { !expected } else { expected };
        let expected = [
            BigUint::from(u8::from(expected < 0)),
            BigUint::try_from(magnitude).unwrap(),
        ];
        assert_eq!(returned(&in_words(&p), p.1), expected, "{left} + {right}");
    }
}

/// The rounding, the total and the distance read each other, so they share one
/// test.
#[test]
fn shares_one_test_between_branches_that_read_each_other() {
    let limit = 2.0_f64.powi(58);
    let floats = [
        0.0,
        -0.0,
        0.5,
        -0.5,
        -1.0,
        2.5,
        -3.75,
        limit - 256.0,
        limit,
        -limit,
        2.0_f64.powi(63),
        1e300,
        -1e300,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        -f64::NAN,
        f64::MIN_POSITIVE,
    ];
    for (float, total) in floats.iter().flat_map(|x| EDGES.map(|y| (*x, y))) {
        let p = program(&[TAG, NAT, NAT], |b| {
            let (float, total) = (opaque_float(b, float), opaque(b, total));
            let rounded = whole(b, float);
            let [tag, magnitude] = sum(b, total, rounded);
            let k = b.constant(NAT, 3);
            let distance = distance(b, rounded, k);
            vec![tag, magnitude, distance]
        });
        let written = in_words(&p);
        assert_eq!(tests(&written), tests(&p.0) + 1, "{float} {total}");
        let as_word = |op: &Op| matches!(op, Op::Truncate { .. });
        assert_eq!(written.ops.iter().filter(|op| as_word(op)).count(), 2);
    }
}

/// A float between -1 and 0 is negative, but its integer part is zero. So the
/// sign of the float must not be used as the sign of the integer.
#[test]
fn does_not_take_the_sign_of_a_float_for_that_of_its_integer_part() {
    for float in [-0.5, 0.5, -1.5, 1.5] {
        let p = program(&[NAT], |b| {
            let float = opaque_float(b, float);
            let [tag, magnitude] = whole(b, float);
            let is_negative = sign_bit(b, float);
            let picked = b.if_(
                is_negative,
                &[NAT],
                |b| {
                    let next = plus(b, magnitude, 1);
                    b.yield_(&[next]);
                },
                |b| b.yield_(&[magnitude]),
            )[0];
            let positive = is_zero(b, tag);
            let more = b.if_(
                positive,
                &[NAT],
                |b| {
                    let more = plus(b, picked, 3);
                    b.yield_(&[more]);
                },
                |b| b.yield_(&[picked]),
            )[0];
            vec![more]
        });
        let written = signed_words(&p.0).unwrap_or_else(|| p.0.clone());
        assert_eq!(returned(&written, p.1), returned(&p.0, p.1), "{float}");
    }
}

/// One arm subtracts the wrong way round, so the arms don't compute the same
/// sum.
#[test]
fn declines_arms_that_disagree() {
    let (p, _) = program(&[TAG, NAT], |b| {
        let ([s, x], [t, y]) = (opaque(b, 5), opaque(b, -3));
        let positive = is_zero(b, s);
        let answer = either(
            b,
            positive,
            |b| {
                let positive = is_zero(b, t);
                either(
                    b,
                    positive,
                    |b| {
                        let sum = b.binary(Binary::Add, x, y);
                        tagged(b, 0, sum)
                    },
                    |b| {
                        let less = plus(b, y, 1);
                        difference(b, less, x)
                    },
                )
            },
            |b| {
                let less = plus(b, x, 1);
                difference(b, y, less)
            },
        );
        answer.to_vec()
    });
    assert!(signed_words(&p).is_none());
}

/// Every arm adds a constant whose top bit is set, which isn't a negative number.
#[test]
fn declines_a_constant_that_fills_a_word() {
    let more = |constant: u64| {
        let (p, _) = program(&[TAG, NAT], |b| {
            let ([s, x], [t, _], [u, _]) = (opaque(b, 5), opaque(b, -3), opaque(b, 2));
            let add = |b: &mut Builder| {
                let sum = plus(b, x, constant);
                tagged(b, 0, sum)
            };
            let [first, second, third] = [s, t, u].map(|tag| is_zero(b, tag));
            let inner = |b: &mut Builder| either(b, third, add, add);
            let middle = |b: &mut Builder| either(b, second, inner, inner);
            either(b, first, middle, middle).to_vec()
        });
        signed_words(&p)
    };
    assert!(more(1).is_some());
    assert!(more(u64::MAX).is_none());
}

/// A negation has only one test that depends on data, and one subtraction after
/// it. That is too little to gain from a word.
#[test]
fn declines_a_negation_alone() {
    let (p, _) = program(&[TAG, NAT], |b| {
        let [tag, x] = opaque(b, 5);
        let positive = is_zero(b, tag);
        let answer = either(
            b,
            positive,
            |b| {
                let zero = b.constant(NAT, 0);
                difference(b, zero, x)
            },
            |b| {
                let next = plus(b, x, 1);
                tagged(b, 0, next)
            },
        );
        answer.to_vec()
    });
    assert!(signed_words(&p).is_none());
}

/// A branch that leaves the loop around it can't be replaced with a sum.
#[test]
fn declines_a_branch_that_leaves() {
    let p = program(&[TAG, NAT], |b| {
        let (x, y) = (opaque(b, 5), opaque(b, -3));
        let held = b.loop_(&x, &[TAG, NAT], |b, held| {
            let held = [held[0], held[1]];
            let positive = is_zero(b, held[0]);
            let next = either(
                b,
                positive,
                |b| {
                    let less = plus(b, y[1], 1);
                    let below = b.binary(Binary::Monus, less, held[1]);
                    let is_positive = is_zero(b, below);
                    b.exit_if(is_positive, |b| b.break_(&y));
                    sum(b, held, y)
                },
                |b| sum(b, held, y),
            );
            b.break_(&next);
        });
        vec![held[0], held[1]]
    });
    // The sums inside the arms are still found.
    in_words(&p);
}
