use barb::Bounds;
use num_bigint::BigUint;

use super::{RegisterShifts, expand_shifts};
use crate::ir::{Binary, Class, Program, evaluate, validate};

/// Moved a place at a time, one goes up through numbers below the least
/// of the result, and the count goes down to zero below its own.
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
    let expanded = expand_shifts(&p, 8, 8, RegisterShifts::Unavailable);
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
