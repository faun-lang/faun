use super::*;
use barb::constructor;
use barb::parameter;
use num_bigint::BigUint;

#[test]
fn uses_naturals_for_unknown_or_overflowing_bounds() {
    for magnitude in [BigUint::from(u64::MAX), BigUint::from(1u8) << 100usize] {
        let mut source = crate::programs::two_and_two_in_barb();
        let add = barb::FnId::at(0);
        let nat = source.params(add)[0];
        let value = source.intern_natural(nat, &magnitude).unwrap();
        let zero = source.intern_number(nat, 0).unwrap();
        source.define(source.entry(), |b, _| {
            let n = b.known(value);
            let sum = b.call(add, &[n, n]);
            b.match_(sum, nat, |b, _, _| b.known(zero))
        });
        let machine = lower_built(&source, &crate::platform::Routines::builtin()).unwrap();
        let body = machine.function(machine.entry()).body().unwrap();
        assert!(machine.walk(body).any(|(op, results)| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            ) && machine.class(results[0]) == Class::Natural
        }));
        if magnitude.bits() > 64 {
            assert!(
                machine
                    .every(body)
                    .any(|op| matches!(op, Op::NaturalConstant(_)))
            );
        }
    }
}

#[test]
fn rejects_unbounded_entry_result() {
    let mut source = crate::programs::two_and_two_in_barb();
    let nat = source.params(barb::FnId::at(0))[0];
    let value = source
        .intern_natural(nat, &(BigUint::from(1u8) << 100usize))
        .unwrap();
    source.define(source.entry(), |b, _| b.known(value));
    let error = lower_built(&source, &crate::platform::Routines::builtin()).unwrap_err();
    assert!(error.contains("unbounded"), "{error}");
}

#[test]
fn keeps_natural_and_word_constants_distinct() {
    let (mut program, main) = Program::new("main");
    let magnitude = BigUint::from(1u8) << 200usize;
    program.define(main, |b, _| {
        let value = b.natural(&magnitude);
        assert_eq!(b.class(value), Class::Natural);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    assert_eq!(program.data(), magnitude.to_bytes_le());
    assert!(!Class::Natural.fits(Class::Word, WordWidth::new(64)));
    assert!(
        !Class::Word.fits(Class::Natural, WordWidth::new(64)),
        "promotion is explicit"
    );
    validate(&program).unwrap();
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "build, lower and inspect each operation's program"
)]
fn lowers_runtime_arithmetic_to_operations() {
    let routines = crate::platform::Routines::builtin();
    for (name, expected) in [
        ("sub", Binary::Monus),
        ("mul", Binary::Mul),
        ("div", Binary::Div),
        ("mod", Binary::Mod),
    ] {
        let mut library = barb::fixture::Library::new();
        let operation = match expected {
            Binary::Monus => library.sub,
            Binary::Mul => library.mul,
            Binary::Div => library.div,
            _ => library.modulo,
        };
        let (nat, less_than, modulo) = (library.nat, library.less_than, library.modulo);
        let two = library.number(2);
        let world = tests::host(&mut library.program, nat);
        let bounded = tests::bounded(&mut library, &world);
        let program = &mut library.program;
        let main = program.declare_named("main!", &[parameter("host", world.host)], world.never);
        program.define(main, |b, args| {
            let count = b.call(world.input, &[args[0]]);
            let two = b.known(two);
            let small = b.call(less_than, &[count, two]);
            let n = b.call(bounded, &[args[0], small, count]);
            let right = if expected == Binary::Monus {
                let other = b.call(world.input, &[args[0]]);
                b.call(modulo, &[other, two])
            } else {
                n
            };
            let result = b.call(operation, &[n, right]);
            b.call(world.exit, &[args[0], result])
        });
        program.set_entry(main);
        barb::test_support::validate(program).unwrap();
        // Run only these passes, so that laws such as `mod(n, n) = 0` don't
        // simplify the operation away before it is lowered.
        barb::test_support::structural(program);
        barb::test_support::normalize(program);
        barb::test_support::fold(program);
        let machine = crate::lower_built_to_machine_ir(program, &routines).unwrap();
        validate(&machine).unwrap();
        let body = machine.function(machine.entry()).body().unwrap();
        assert!(
            machine
                .every(body)
                .any(|op| matches!(op, Op::Binary { op, .. } if *op == expected)),
            "{name}"
        );
        assert!(
            !machine.every(body).any(|op| matches!(op, Op::Loop { .. })),
            "{name} must not become a portable value-counting loop"
        );
        assert_eq!(
            machine
                .every(body)
                .filter(|op| matches!(op, Op::If { .. }))
                .count(),
            1,
            "{name}: only the count's guard branches; a monus needs none of its own"
        );
        assert!(
            (0..machine.values_count())
                .all(|index| machine.class(ValueId::at(index)) != Class::Natural)
        );
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the guard, its entry and the lowering check are one program"
)]
fn refines_bounds_after_early_exit() {
    let routines = crate::platform::Routines::builtin();
    let mut library = barb::fixture::Library::new();
    let two = library.number(2);
    let zero_value = library.number(0);
    let (nat, bool_, true_) = (library.nat, library.bool_, library.true_);
    let (add, less_than) = (library.add, library.less_than);
    let p = &mut library.program;
    let host = p.declare_type("Host");
    p.define_type(host, &[constructor("Host", &[])]);
    let never = p.declare_type("Never");
    p.define_type(never, &[]);
    let exit = p.declare("exit!", &[host, nat], never);
    let input = p.declare("read_byte!", &[host], nat);
    // bounded!(h, True, n) -> n
    // bounded!(h, False, n) -> exit!(h, Zero)
    let bounded = p.declare("bounded!", &[host, bool_, nat], nat);
    p.define(bounded, |b, args| {
        b.match_(args[1], bool_, |b, ctor, _| {
            if ctor == true_ {
                args[2]
            } else {
                let zero_value = b.known(zero_value);
                b.call(exit, &[args[0], zero_value])
            }
        })
    });
    let main = p.declare_named("main!", &[parameter("host", host)], never);
    p.define(main, |b, args| {
        let count = b.call(input, &[args[0]]);
        let two = b.known(two);
        let below = b.call(less_than, &[count, two]);
        let n = b.call(bounded, &[args[0], below, count]);
        let sum = b.call(add, &[n, n]);
        b.call(exit, &[args[0], sum])
    });
    p.set_entry(main);
    let mut program = library.program;
    barb::test_support::validate(&program).unwrap();
    barb::test_support::normalize(&mut program);
    barb::test_support::fold(&mut program);
    let facts = barb::test_support::analyze(&program);
    let body = program.function(program.entry()).body().unwrap();
    let sum = program.bindings(body.bindings).iter().copied().find(|expr| {
        matches!(program.expr(*expr), barb::Expr::Call(called, _) if facts.operation(called) == Some(barb::Operation::Add))
    }).expect("runtime addition");
    assert_eq!(facts.expression_bounds(sum), barb::Bounds::new(0, Some(2)));
    let machine = lower_built(&program, &routines).unwrap();
    assert!((0..machine.values_count()).all(|at| machine.class(ValueId::at(at)) != Class::Natural));
}

/// Tests a word with a number wider than a word, on targets with narrow words.
/// The sum can be larger than a word holds.
#[test]
fn evaluates_word_with_wider_number_at_the_wider() {
    use super::split_tests::{Signature, pairs, program, same};
    let wide = Class::fixed(40);
    for word_bits in [16, 32] {
        let arithmetic = WordWidth::new(word_bits);
        for (op, result) in [
            (barb::Operation::Add, Class::fixed(41)),
            (barb::Operation::Mul, Class::fixed(56)),
            (barb::Operation::Or, wide),
            (barb::Operation::And, Class::fixed(16)),
            (barb::Operation::Xor, wide),
            (barb::Operation::Div, wide),
            (barb::Operation::Mod, wide),
        ] {
            for params in [[wide, Class::Word], [Class::Word, wide]] {
                let (p, test) = program(&params, &[result], |b, args| {
                    vec![arithmetic.lower(b, op, result, args[0], args[1])]
                });
                let widths = params.map(|class| class.width().unwrap_or(16));
                let cases: Vec<_> = pairs(widths[0], widths[1])
                    .into_iter()
                    .map(|(x, y)| vec![x, y])
                    .collect();
                let signature = Signature {
                    params: &params,
                    results: &[result],
                };
                same(&p, test, signature, &cases);
            }
        }
    }
}

/// A result is known to fit the bounds that were proved for it.
///
/// If it is narrower than the operands, it can therefore be read without a
/// conversion that truncates. A result wider than a word, or one from a
/// natural, needs a normal conversion.
#[test]
fn reads_a_proved_result_without_truncating_it() {
    use super::split_tests::program;
    let (wide, narrow) = (Class::fixed(40), Class::fixed(8));
    for (op, dividend, word, fitted) in [
        (barb::Operation::Div, wide, 64, true),
        (barb::Operation::Mod, wide, 64, true),
        (barb::Operation::Add, wide, 64, true),
        (barb::Operation::Mul, wide, 64, true),
        (barb::Operation::Add, wide, 32, false),
        (barb::Operation::Mod, Class::Natural, 64, false),
    ] {
        let (p, _) = program(&[dividend, wide], &[narrow], |b, args| {
            vec![WordWidth::new(word).lower(b, op, narrow, args[0], args[1])]
        });
        assert_eq!(
            !p.fitted.is_empty(),
            fitted,
            "{op:?} of {dividend:?} in {word}"
        );
    }
}

/// Tests dividing a wide number by a word when the least possible quotient is
/// greater than any word. The bounds of the quotient must not be applied to the
/// divisor.
#[test]
fn divides_by_a_word_below_the_quotients_least() {
    use super::split_tests::{Signature, program, same};
    let dividend: u64 = 140_737_488_355_333;
    let wide = Class::Bounded(barb::Bounds::at(dividend));
    for word_bits in [16, 32] {
        let arithmetic = WordWidth::new(word_bits);
        let quotient = Class::Bounded(barb::Bounds::new(
            dividend / ((1u64 << word_bits) - 1),
            Some(dividend),
        ));
        let params = [wide, Class::Word];
        let (p, test) = program(&params, &[quotient], |b, args| {
            vec![arithmetic.lower(b, barb::Operation::Div, quotient, args[0], args[1])]
        });
        let cases: Vec<_> = [1u64, 2, 3, 0xffff]
            .into_iter()
            .map(|divisor| vec![BigUint::from(dividend), BigUint::from(divisor)])
            .collect();
        let signature = Signature {
            params: &params,
            results: &[quotient],
        };
        same(&p, test, signature, &cases);
    }
}

#[test]
fn joins_word_with_wider_number_at_the_wider() {
    let zero = Class::Bounded(barb::Bounds::at(0));
    for word_bits in [16, 32] {
        let word = WordWidth::new(word_bits);
        let below = Class::fixed(word_bits - 1);
        let above = Class::fixed(word_bits + 1);
        for (a, b, joined) in [
            (Class::Word, below, Class::Word),
            (Class::Word, Class::fixed(word_bits), Class::Word),
            (Class::Word, above, above),
            (Class::Word, Class::fixed(64), Class::fixed(64)),
            (Class::Word, Class::Natural, Class::Natural),
            (Class::Word, Class::Address, Class::Word),
            (Class::Word, zero, Class::Word),
            (below, above, above),
            (above, Class::Natural, Class::Natural),
        ] {
            assert_eq!(word.widest(a, b), joined, "{word_bits}: {a:?}, {b:?}");
            assert_eq!(word.widest(b, a), joined, "{word_bits}: {b:?}, {a:?}");
        }
    }
    let word = WordWidth::new(64);
    assert_eq!(word.widest(Class::Word, Class::fixed(64)), Class::Word);
}

/// A bounded number fits in a word if it has no more bits than the word. On a
/// 16-bit target, a 17-bit number takes two words.
#[test]
fn word_holds_numbers_no_wider_than_itself() {
    let zero = Class::Bounded(barb::Bounds::at(0));
    for word_bits in [16, 32, 64] {
        let word = WordWidth::new(word_bits);
        for bits in [1, 8, 15, 16, 17, 31, 32, 33, 63, 64] {
            assert_eq!(
                Class::fixed(bits).fits(Class::Word, word),
                bits <= word_bits,
                "{bits} bits in a word of {word_bits}"
            );
        }
        assert!(zero.fits(Class::Word, word));
        assert!(!Class::Natural.fits(Class::Word, word));
        assert!(!Class::Word.fits(Class::fixed(word_bits), word));
        assert!(!Class::Address.fits(Class::Word, word));
        // The word's width doesn't matter between two bounded numbers.
        assert!(Class::fixed(40).fits(Class::fixed(48), word));
        assert!(!Class::fixed(48).fits(Class::fixed(40), word));
    }
}

/// Tests joining, comparing and subtracting a word and a wider number, on
/// targets with narrow words. The upper bits of the wider number must be kept.
#[test]
fn keeps_wider_number_joined_or_compared_with_word() {
    use super::split_tests::{Signature, pairs, program, same};
    let wide = Class::fixed(40);
    for word_bits in [16, 32] {
        let arithmetic = WordWidth::new(word_bits);
        let joined = arithmetic.widest(Class::Word, wide);
        for params in [[wide, Class::Word], [Class::Word, wide]] {
            let results = [joined, joined, wide];
            let (p, test) = program(&params, &results, |b, args| {
                let less = arithmetic.compare(b, Relation::Less, args[0], args[1]);
                let least = b.if_(
                    less,
                    &[joined],
                    |b| {
                        let left = arithmetic.at(b, args[0], joined);
                        b.yield_(&[left]);
                    },
                    |b| {
                        let right = arithmetic.at(b, args[1], joined);
                        b.yield_(&[right]);
                    },
                )[0];
                let equal = arithmetic.compare(b, Relation::Equal, args[0], args[1]);
                let equal = arithmetic.at(b, equal, joined);
                let monus = arithmetic.lower(b, barb::Operation::Monus, wide, args[0], args[1]);
                vec![least, equal, monus]
            });
            let widths = params.map(|class| class.width().unwrap_or(16));
            let cases: Vec<_> = pairs(widths[0], widths[1])
                .into_iter()
                .map(|(x, y)| vec![x, y])
                .collect();
            let signature = Signature {
                params: &params,
                results: &results,
            };
            same(&p, test, signature, &cases);
        }
    }
}

/// Computing a power starts with one and halves the exponent until it is zero.
///
/// Both are below the least values that the result and the exponent can have,
/// so the bounds of those must not be applied. The test uses exponents from
/// three to nine.
#[test]
fn powers_pass_below_their_least() {
    let exponent = Class::Bounded(barb::Bounds::new(3, Some(9)));
    for base in [2u64, 3] {
        let power = Class::Bounded(barb::Bounds::new(base.pow(3), Some(base.pow(9))));
        let (p, test) = split_tests::program(&[exponent], &[power], |b, args| {
            let base = b.constant(Class::Bounded(barb::Bounds::at(base)), base);
            vec![WordWidth::new(64).lower(b, barb::Operation::Pow, power, base, args[0])]
        });
        for times in 3..=9u32 {
            let evaluation = evaluate::evaluate(
                &p,
                test,
                &[BigUint::from(times)],
                evaluate::Config::default(),
                &mut evaluate::RejectHost,
            )
            .unwrap_or_else(|error| panic!("{base} to the {times}: {error:?}"));
            assert_eq!(
                evaluation.returned().unwrap(),
                [BigUint::from(base.pow(times))]
            );
        }
    }
}

#[test]
fn exact_subtraction_can_narrow_after_reading_both_operands() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let byte = b.constant(Class::fixed(8), 57);
        let zero = b.constant(Class::fixed(8), 48);
        let digit = Class::Bounded(barb::Bounds::new(0, Some(9)));
        let value = b.word().exact(b, barb::Operation::Monus, digit, byte, zero);
        assert_eq!(b.class(value), digit);
        let answer = b.convert(Class::Word, value);
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    assert_eq!(test_support::returned(&p, main), [BigUint::from(9u8)]);
    let body = p.function(main).body().unwrap();
    assert!(p.every(body).any(|op| matches!(
        op,
        Op::Binary {
            op: Binary::Sub,
            ..
        }
    )));
}
