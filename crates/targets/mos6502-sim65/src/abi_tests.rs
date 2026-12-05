use faun_core::ir::{Binary, Class, Program, validate};
use faun_core::programs::abi::{self, Transfer};
use faun_core::targets::Target;

use crate::Mos6502Sim65;

#[test]
fn rejects_valid_ir_outside_the_function_calling_convention() {
    for (params, returns, diagnostic) in [(5, 1, "5 parameters"), (0, 5, "5 results")] {
        let program = abi::function(params, returns);
        validate(&program).unwrap();
        let error = Mos6502Sim65.accepts(&program).unwrap_err();
        assert!(error.contains("mos6502-sim65 function `wide`"), "{error}");
        assert!(error.contains(diagnostic), "{error}");
    }
}

/// A function answers as many values as it has pairs to leave them in,
/// two addresses among them, with no cell made to carry them.
#[test]
fn a_function_answers_as_many_values_as_it_has_pairs_for() {
    for returns in 1..=4 {
        let program = abi::function(4, returns);
        validate(&program).unwrap();
        Mos6502Sim65.accepts(&program).unwrap();
        Mos6502Sim65.emit(&program);
    }
    let program = abi::pointer_pair();
    validate(&program).unwrap();
    Mos6502Sim65.accepts(&program).unwrap();
    Mos6502Sim65.emit(&program);
}

/// A region's edge carries as many values as a program hands it, each to a
/// place of its own: only a call is held to what the convention passes.
#[test]
fn a_region_edge_carries_more_values_than_a_call_passes() {
    let program = abi::function(4, 1);
    validate(&program).unwrap();
    Mos6502Sim65.accepts(&program).unwrap();
    Mos6502Sim65.emit(&program);
    for kind in [Transfer::If, Transfer::LoopState, Transfer::LoopResults] {
        for count in [2, 3, 9, 40] {
            let program = abi::region(kind, count);
            validate(&program).unwrap();
            Mos6502Sim65.accepts(&program).unwrap();
            Mos6502Sim65.emit(&program);
        }
    }
}

/// A function holding `pairs` places at once: that many values worked out,
/// then added up, so each is wanted until its turn comes, and the first sum
/// is wanted beside all of them.
fn frame(pairs: usize) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let values: Vec<_> = (1..pairs)
            .map(|_| b.binary(Binary::Add, zero, zero))
            .collect();
        let total = values[1..].iter().fold(values[0], |total, &value| {
            b.binary(Binary::Add, total, value)
        });
        b.ret(&[total]);
    });
    program
}

#[test]
fn checks_actual_spill_plan_before_emission() {
    // Sixteen home pairs are not part of the software frame, a slot is
    // held by one value at a time, and sixteen pages hold 2048 of them:
    // 600 take five pages, which is as many as fit beside the code that
    // fills them.
    let fitting = frame(16 + 600);
    validate(&fitting).unwrap();
    Mos6502Sim65.accepts(&fitting).unwrap();
    Mos6502Sim65.emit(&fitting);
    let oversized = frame(16 + 2049);
    validate(&oversized).unwrap();
    let error = Mos6502Sim65.accepts(&oversized).unwrap_err();
    assert!(
        error.contains("function `main`: frame exceeds 4096 bytes"),
        "{error}"
    );
}
