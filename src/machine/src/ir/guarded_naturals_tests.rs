use super::test_support::returned;
use super::{
    Binary, Builder, Class, Program, Relation, ValueId, guarded_naturals::guarded_naturals,
    validate,
};

/// Writes a natural whose value the compiler can't see.
fn opaque(b: &mut Builder, value: u64) -> ValueId {
    let held = b.constant(Class::Word, value);
    let word = b.loop_(&[held], &[Class::Word], |b, state| b.break_(&[state[0]]))[0];
    b.convert(Class::Natural, word)
}

/// Adds `at + 1` and `at`, read as a word, if `at < bound`. Otherwise returns
/// 0.
fn guarded(bound: impl FnOnce(&mut Builder) -> ValueId) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let at = opaque(b, 5);
        let bound = bound(b);
        let below = b.compare(Relation::Less, at, bound);
        let answer = b.if_(
            below,
            &[Class::Word],
            |b| {
                let one = b.constant(Class::Natural, 1);
                let next = b.binary(Binary::Add, at, one);
                let next = b.convert(Class::Word, next);
                let word = b.convert(Class::Word, at);
                let sum = b.binary(Binary::Add, next, word);
                b.yield_(&[sum]);
            },
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
        );
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

/// In the arm where `at < 100`, `at` is a small number, so its conversion is
/// fitted.
#[test]
fn reads_a_natural_below_a_small_bound_as_a_number() {
    let constant = guarded(|b| b.constant(Class::Natural, 100));
    let natural = guarded(|b| b.natural(&100u8.into()));
    for p in [constant, natural] {
        let narrowed = guarded_naturals(&p, 64).expect("the arm reads `at`");
        validate(&narrowed).unwrap();
        assert!(!narrowed.fitted.is_empty(), "{narrowed:?}");
        assert_eq!(returned(&narrowed, narrowed.entry()), [11u8.into()]);
    }
}

/// A bound above half of a word doesn't make `at` a small number, because a
/// natural that large is an object.
#[test]
fn leaves_a_natural_below_a_large_bound() {
    let most = (1 << 63) + 1;
    let constant = guarded(|b| b.constant(Class::Natural, most));
    let natural = guarded(|b| b.natural(&most.into()));
    for p in [constant, natural] {
        assert!(guarded_naturals(&p, 64).is_none());
    }
}

use super::{Direction, Op};
use barb::float::Format;

fn finite(b: &mut Builder, input: ValueId, format: Format, limit: u64) -> ValueId {
    let bits = Class::fixed(format.bits());
    let magnitude = b.convert(Class::fixed(format.bits() - 1), input);
    let cap = b.constant(bits, limit);
    let small = b.compare(Relation::Less, magnitude, cap);
    b.if_(
        small,
        &[Class::Natural],
        |b| {
            let whole = b.truncate(format, magnitude);
            let number = b.convert(Class::Natural, whole);
            b.yield_(&[number]);
        },
        |b| {
            let large = b.constant(Class::Natural, u64::MAX);
            b.yield_(&[large]);
        },
    )[0]
}

fn truncation(pattern: u64, format: Format, limit: u64) -> Program {
    with_consumer(pattern, format, limit, |b, result| {
        b.convert(Class::Word, result)
    })
}

fn with_consumer(
    pattern: u64,
    format: Format,
    limit: u64,
    consume: impl FnOnce(&mut Builder, ValueId) -> ValueId,
) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(super::Layout { word_bits: 64 }).unwrap();
    p.define(main, |b, _| {
        let bits = Class::fixed(format.bits());
        let stored = b.constant(bits, pattern);
        let input = b.loop_(&[stored], &[bits], |b, args| b.break_(&[args[0]]))[0];
        let (fraction, width) = if format == Format::Binary64 {
            (52, 11)
        } else {
            (23, 8)
        };
        let shifted = b.shift(bits, Direction::Down, input, fraction);
        let field = b.convert(Class::fixed(width), shifted);
        let max = b.constant(Class::fixed(width), (1 << width) - 1);
        let exceptional = b.compare(Relation::Equal, field, max);
        let result = b.if_(
            exceptional,
            &[Class::Natural],
            |b| {
                let answer = b.constant(Class::Natural, 99);
                b.yield_(&[answer]);
            },
            |b| {
                let answer = finite(b, input, format, limit);
                b.yield_(&[answer]);
            },
        )[0];
        let word = consume(b, result);
        b.ret(&[word]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn specialize_only_the_proven_truncation_path() {
    for format in [Format::Binary32, Format::Binary64] {
        let limit = format.power_of_two(63);
        let inf = format.infinity();
        let sign = format.sign();
        for pattern in [
            0,
            1,
            sign,
            format.power_of_two(5),
            limit - 1,
            limit,
            sign | limit,
            inf,
            inf + 1,
            sign | inf,
        ] {
            let p = truncation(pattern, format, limit);
            let fast = guarded_naturals(&p, 64).unwrap();
            validate(&fast).unwrap();
            assert_eq!(returned(&fast, fast.entry()), returned(&p, p.entry()));
            assert_eq!(
                fast.ops
                    .iter()
                    .filter(|op| matches!(op, Op::Truncate { .. }))
                    .count(),
                2
            );
        }
        let p = truncation(0, format, limit - 1);
        assert!(guarded_naturals(&p, 64).is_none());
        assert!(guarded_naturals(&truncation(0, format, limit), 32).is_none());
    }
}

fn capped(b: &mut Builder, value: ValueId, offset: u64, shared: bool) -> ValueId {
    let sum = if offset != 0 {
        let delta = b.constant(Class::fixed(4), offset);
        let delta = b.convert(Class::Natural, delta);
        b.binary(Binary::Add, value, delta)
    } else {
        value
    };
    let cap = b.constant(Class::Natural, 12);
    let below = b.compare(Relation::Less, sum, cap);
    let clamped = b.if_(
        below,
        &[Class::Word],
        |b| {
            let word = b.convert(Class::Word, sum);
            b.yield_(&[word]);
        },
        |b| {
            let max = b.constant(Class::Word, 12);
            b.yield_(&[max]);
        },
    )[0];
    if shared {
        let original = b.convert(Class::Word, value);
        b.binary(Binary::Xor, original, clamped)
    } else {
        clamped
    }
}

#[test]
fn cap_only_when_no_use_observes_the_large_value() {
    let format = Format::Binary64;
    let limit = format.power_of_two(63);
    for pattern in [
        0,
        8.75_f64.to_bits(),
        12.0_f64.to_bits(),
        limit - 1,
        limit,
        format.infinity(),
    ] {
        for (offset, shared) in [(0, false), (3, false), (0, true), (3, true)] {
            let p = with_consumer(pattern, format, limit, |b, v| capped(b, v, offset, shared));
            let fast = guarded_naturals(&p, 64).unwrap();
            validate(&fast).unwrap();
            assert_eq!(returned(&fast, fast.entry()), returned(&p, p.entry()));
            let clipped = fast.regions.ids().any(|region| {
                fast.walk(region).any(|(op, outs)| {
                    matches!(op, Op::If { .. }) && fast.class(outs[0]) == Class::fixed(63)
                })
            });
            assert_eq!(clipped, !shared);
        }
    }
}
