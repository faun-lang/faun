//! Packing the values passed at calls and branches must not change a program's
//! results.
use num_bigint::BigUint;

use super::evaluate::RejectHost;
use super::*;
use crate::programs::abi::{self, Transfer};

fn result(program: &Program) -> Vec<BigUint> {
    validate(program).expect("a valid program");
    evaluate::evaluate(
        program,
        program.entry(),
        &[],
        evaluate::Config::default(),
        &mut RejectHost,
    )
    .expect("an evaluation")
    .returned()
    .expect("a returning program")
    .to_vec()
}

/// Returns whether every call, branch and loop is within the limits, except for
/// the entry's signature.
fn within(program: &Program, params: usize, results: usize, transfers: usize) -> bool {
    let entry = program.entry();
    program.functions.iter_enumerated().all(|(id, function)| {
        id == entry
            || (function.params.len() <= params && function.returns.classes().len() <= results)
    }) && program
        .ops
        .iter()
        .zip(&program.results)
        .all(|(op, returned)| match *op {
            Op::If { .. } => returned.len() <= transfers,
            Op::Loop { initial, .. } => initial.len() <= transfers && returned.len() <= transfers,
            _ => true,
        })
}

fn programs() -> Vec<Program> {
    let mut value = vec![
        abi::function(7, 3),
        abi::function(5, 2),
        abi::function(1, 1),
        abi::function(0, 0),
    ];
    for kind in [Transfer::If, Transfer::LoopState, Transfer::LoopResults] {
        value.push(abi::region(kind, 3));
    }
    value
}

#[test]
fn preserves_results_at_each_packing_budget() {
    for original in programs() {
        let expected = result(&original);
        for (params, results, transfers) in [(1, 1, 1), (2, 1, 2), (4, 1, 2), (6, 2, 3)] {
            let fitted = fit(&original, Budget::new(params, results, transfers));
            assert!(within(&fitted, params, results, transfers));
            assert_eq!(result(&fitted), expected, "{params}/{results}/{transfers}");
        }
    }
}

#[test]
fn preserves_ir_within_budget() {
    for original in programs() {
        let fitted = fit(&original, Budget::UNLIMITED);
        assert_eq!(fitted.ops, original.ops);
        assert_eq!(fitted.signature, original.signature);
    }
}

#[test]
fn preserves_leading_and_first_packed_names() {
    let original = abi::function(7, 3);
    let fitted = fit(&original, Budget::new(4, 2, 2));
    let wide = FunctionId::at(1);
    let params = fitted.signature(fitted.function(wide).params);
    assert_eq!(params[..3], [Class::Word; 3]);
    assert!(matches!(params[3..], [packed] if packed.is_cell()));
    let returns = fitted.signature(fitted.function(wide).returns.classes());
    assert!(matches!(returns, [Class::Word, packed] if packed.is_cell()));
    assert_eq!(
        fitted.parameter_names(wide).collect::<Vec<_>>(),
        ["v0", "v1", "v2", "v3"]
    );
    // The target fixes the signature of the entry, so it isn't changed.
    assert_eq!(
        fitted.signature(fitted.function(fitted.entry()).returns.classes()),
        [Class::Word]
    );
}

#[test]
fn only_zeros_common_to_every_call_can_avoid_packing() {
    for (second, tail) in [(0, false), (1, false), (0, true)] {
        let (mut source, main) = Program::new("main");
        let wide = source.declare("wide", &[Class::Word; 4], &[Class::Word]);
        source.define(wide, |b, args| {
            let left = b.binary(Binary::Add, args[0], args[1]);
            let right = b.binary(Binary::Add, args[2], args[3]);
            let result = b.binary(Binary::Mul, left, right);
            b.ret(&[result]);
        });
        let caller = source.declare("caller", &[], &[Class::Word]);
        source.define(main, |b, _| {
            let result = b.call(caller, &[]);
            b.ret(&result);
        });
        source.define(caller, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let two = b.constant(Class::Word, 2);
            let other = b.constant(Class::Word, second);
            let first = b.call(wide, &[zero, two, zero, two])[0];
            let args = [other, first, zero, two];
            if tail {
                b.tail_call(wide, &args);
            } else {
                let result = b.call(wide, &args);
                b.ret(&result);
            }
        });
        let fitted = fit(&source, Budget::new(2, 1, 1));
        assert_eq!(result(&source), result(&fitted));
        assert!(within(&fitted, 2, 1, 1));
        let params = fitted.signature(fitted.function(wide).params);
        assert_eq!(params[1].is_cell(), second != 0 || tail);
        if second == 0 && !tail {
            assert_eq!(
                fitted.parameter_names(wide).collect::<Vec<_>>(),
                ["v1", "v3"]
            );
        }
    }
}
