use barb::Bounds;
use num_bigint::BigUint;

use super::{RegisterShifts, expand_shifts};
use crate::ir::test_support::returned;
use crate::ir::{Binary, Class, Program, evaluate, validate};

/// A value with a width of zero bits stays zero when it is shifted.
#[test]
fn moves_zero_width_value_any_distance() {
    for op in [Binary::ShiftUp, Binary::ShiftDown] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let zero = b.constant(Class::fixed(0), 0);
            let count = b.constant(Class::Word, 3);
            let moved = b.binary_at(Class::fixed(0), op, zero, count);
            let answer = b.convert(Class::Word, moved);
            b.ret(&[answer]);
        });
        let expanded = expand_shifts(p.clone(), 8, 8, RegisterShifts::Unavailable);
        validate(&expanded).unwrap();
        assert_eq!(returned(&expanded, main), [BigUint::ZERO], "{op:?}");
    }
}

/// This target shifts by one place at a time. The value passes through numbers
/// below the result's lower bound, and the count goes below its own.
#[test]
fn moves_a_place_at_a_time_below_the_least() {
    let count = Class::Bounded(Bounds {
        low: 3,
        high: Some(5),
    });
    let moved = Class::Bounded(Bounds {
        low: 8,
        high: Some(32),
    });
    let (mut p, main) = Program::new("main");
    let test = p.declare("test", &[count], &[moved]);
    p.define(test, |b, args| {
        let one = b.constant(Class::Bounded(Bounds::at(1)), 1);
        let result = b.binary_at(moved, Binary::ShiftUp, one, args[0]);
        b.ret(&[result]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let expanded = expand_shifts(p.clone(), 8, 8, RegisterShifts::Unavailable);
    validate(&expanded).unwrap();
    for places in 3..=5u8 {
        let evaluation = evaluate::evaluate(
            &expanded,
            test,
            &[BigUint::from(places)],
            evaluate::Config::default(),
            &mut evaluate::RejectHost,
        )
        .unwrap_or_else(|error| panic!("1 << {places}: {error:?}"));
        assert_eq!(
            evaluation.returned().unwrap(),
            [BigUint::from(1u8) << places]
        );
    }
}
