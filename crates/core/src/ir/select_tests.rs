use super::evaluate::{Config, RejectHost, evaluate};
use super::*;
use crate::programs::selects;
use num_bigint::BigUint;

fn every() -> Vec<(&'static str, Program, u8)> {
    let mut every = selects::narrow().to_vec();
    every.push(("chooses wide numbers", selects::chooses_wide_numbers(), 2));
    every.push(("chooses frame slots", selects::chooses_frame_slots(), 21));
    every
}

fn returned(p: &Program) -> Vec<BigUint> {
    let evaluation = evaluate(p, p.entry(), &[], Config::default(), &mut RejectHost)
        .unwrap_or_else(|error| panic!("{error}"));
    evaluation.returned().expect("a return").to_vec()
}

/// A program whose entry chooses between `values` of `class` by `condition`
/// of `condition_class`, with its error, if validation finds one.
fn checked(condition_class: Class, class: Class) -> Result<(), String> {
    let (mut p, main) = crate::programs::program("main");
    let f = p.declare("f", &[condition_class, class, class], &[]);
    p.define(f, |b, args| {
        b.select(args[0], args[1], args[2]);
        b.ret(&[]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&p)
}

#[test]
fn accepts_choices_of_values_a_register_holds() {
    let condition = Class::fixed(1);
    for class in [
        Class::Word,
        Class::fixed(64),
        Class::Address,
        Class::Frame(Slot::Borrowed),
    ] {
        checked(condition, class).unwrap_or_else(|error| panic!("{class:?}: {error}"));
    }
    for (name, p, _) in every() {
        validate(&p).unwrap_or_else(|error| panic!("{name}: {error}"));
    }
}

#[test]
fn rejects_choices_of_objects_and_wide_conditions() {
    let condition = Class::fixed(1);
    for (case, result) in [
        ("naturals", checked(condition, Class::Natural)),
        (
            "cells",
            checked(condition, Class::Cell(crate::programs::CELLS)),
        ),
        ("a word condition", checked(Class::Word, Class::Word)),
    ] {
        assert!(result.is_err(), "{case} was accepted");
    }
    let (mut p, main) = Program::new("main");
    let f = p.declare("f", &[condition, Class::Word, Class::Address], &[]);
    p.define(f, |b, args| {
        b.select(args[0], args[1], args[2]);
        b.ret(&[]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    assert!(validate(&p).is_err(), "values of two classes were accepted");
}

/// Interpreted, and interpreted again once each select is a branch.
#[test]
fn interprets_choices_and_their_branches_alike() {
    for (name, p, status) in every() {
        let expected = vec![BigUint::from(status)];
        assert_eq!(returned(&p), expected, "{name}");
        let branched = expand_selects(&p);
        validate(&branched).unwrap_or_else(|error| panic!("{name}: {error}"));
        assert!(
            !branched
                .ops
                .iter()
                .any(|op| matches!(op, Op::Select { .. })),
            "{name}"
        );
        assert_eq!(returned(&branched), expected, "{name} as branches");
    }
}

/// A known condition chooses its value, and so do two values that are one;
/// an unknown condition between two values stays a choice.
#[test]
fn folds_choices_known_before_they_run() {
    for (condition, same, folded) in [
        (Some(1), false, true),
        (Some(0), false, true),
        (None, true, true),
        (None, false, false),
    ] {
        let (mut p, main) = Program::new_with_params("main", &[("flag", Class::fixed(1))]);
        p.define(main, |b, args| {
            let flag = condition.map_or(args[0], |known| b.constant(Class::fixed(1), known));
            let three = b.constant(Class::Word, 3);
            let four = b.binary(Binary::Add, three, args[0]);
            let other = if same { three } else { four };
            let chosen = b.select(flag, three, other);
            b.ret(&[chosen]);
        });
        let simplified = simplify::simplify(&p, Optimization::Unspecified);
        let selects = simplified
            .ops
            .iter()
            .filter(|op| matches!(op, Op::Select { .. }))
            .count();
        assert_eq!(selects == 0, folded, "{condition:?} {same}");
    }
}

#[test]
fn prints_a_choice() {
    let text = selects::chooses_words().render();
    assert!(text.contains("select "), "{text}");
}

/// A rewrite copies a choice at the class it was written with, though the
/// first value it chooses from is narrower than the second.
#[test]
fn copies_a_choice_at_its_own_class() {
    let (mut p, main) =
        Program::new_with_params("main", &[("flag", Class::fixed(1)), ("wide", Class::Word)]);
    p.define(main, |b, args| {
        let narrow = b.constant(Class::fixed(7), 5);
        let chosen = b.select_at(Class::Word, args[0], narrow, args[1]);
        b.ret(&[chosen]);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    let copied = simplify::simplify(&p, Optimization::Unspecified);
    validate(&copied).unwrap_or_else(|error| panic!("{error}"));
}

/// The value chosen fits the result, so a number may be chosen from wider
/// ones held in a register.
#[test]
fn chooses_a_byte_from_words() {
    let (mut p, main) =
        Program::new_with_params("main", &[("flag", Class::fixed(1)), ("wide", Class::Word)]);
    p.define(main, |b, args| {
        let narrow = b.constant(Class::fixed(8), 5);
        let chosen = b.select_at(Class::fixed(8), args[0], narrow, args[1]);
        let chosen = b.convert(Class::Word, chosen);
        b.ret(&[chosen]);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
}
