use faun_machine::ir::{Binary, Class, Program, validate};
use faun_machine::programs::abi::{self, Transfer};
use faun_machine::targets::Target;

use crate::Mos6502Sim65;

#[test]
fn rejects_functions_beyond_calling_convention() {
    for (params, returns, diagnostic) in [(17, 1, "17 parameters"), (0, 5, "5 results")] {
        let program = abi::function(params, returns);
        validate(&program).unwrap();
        let error = Mos6502Sim65.accepts(&program).unwrap_err();
        assert!(error.contains("mos6502-sim65 function `wide`"), "{error}");
        assert!(error.contains(diagnostic), "{error}");
    }
}

#[test]
fn accepts_up_to_four_results() {
    for returns in 1..=4 {
        let program = abi::function(16, returns);
        validate(&program).unwrap();
        Mos6502Sim65.accepts(&program).unwrap();
        Mos6502Sim65.emit(&program);
    }
    let program = abi::pointer_pair();
    validate(&program).unwrap();
    Mos6502Sim65.accepts(&program).unwrap();
    Mos6502Sim65.emit(&program);
}

/// A call of sixteen parameters passes each in its own pair, and one of
/// seventeen packs what is past the fifteenth into a cell.
#[test]
fn passes_sixteen_parameters_without_a_cell() {
    let cells = |params| {
        let prepared = Mos6502Sim65.prepare(&abi::function(params, 1)).unwrap();
        prepared.render().contains("nat.allocate")
    };
    assert!(!cells(16));
    assert!(cells(17));
}

/// Only a call is limited to what the calling convention passes.
#[test]
fn accepts_region_edges_beyond_call_limit() {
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

/// Each value is live until it is added, and the first sum is live beside
/// all of them, so `pairs` places are live at once.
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
    // Sixteen home pairs are outside the software frame, and a slot contains
    // one value at a time. Sixteen pages contain 2048 slots; 600 slots take
    // five pages, as many as fit beside the code that fills them.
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
