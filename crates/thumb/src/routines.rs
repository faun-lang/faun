//! The routines the code generator answers itself.

use crate::assembler::Literal;
use crate::select::Operation;
use faun_core::ir::{Class, Width};
use faun_core::platform::{Parameter, Returns, Routine};

/// The routines a host module drives a device with.
///
/// `peek8!` to `poke32!` each read or write one register once, at its own
/// width. `wait_interrupt!` returns once an interrupt is pending. No handler
/// runs: a target masks interrupts where a program starts, and the program
/// reads what happened from the device that asked.
#[must_use]
pub fn device_routines() -> Vec<Routine> {
    let word = Parameter::Scalar(Class::Word);
    [
        ("8", Class::fixed(8)),
        ("16", Class::fixed(16)),
        ("32", Class::Word),
    ]
    .into_iter()
    .flat_map(|(bits, class)| {
        [
            device_routine(format!("peek{bits}!"), vec![word], Returns::Value(class)),
            device_routine(format!("poke{bits}!"), vec![word, word], Returns::Unit),
        ]
    })
    .chain([device_routine(
        "wait_interrupt!".to_owned(),
        Vec::new(),
        Returns::Unit,
    )])
    .collect()
}

/// The first argument is the host module's own token, so no program can
/// reach an address of its choosing.
const fn device_routine(name: String, parameters: Vec<Parameter>, returns: Returns) -> Routine {
    Routine {
        name,
        offered: true,
        authority: true,
        parameters,
        returns,
        built: None,
        consumes: false,
    }
}

/// Acceptance checks every routine against what the target provides.
pub(crate) fn operation(name: &str) -> Operation {
    let load = |width| Operation::Load { width, offset: 0 };
    let store = |width| Operation::Store { width, offset: 0 };
    match name {
        "peek8!" => load(Width::Byte),
        "peek16!" => load(Width::Bits16),
        "peek32!" => load(Width::Word),
        "poke8!" => store(Width::Byte),
        "poke16!" => store(Width::Bits16),
        "poke32!" => store(Width::Word),
        "heap_start" => Operation::Constant(Literal::HeapStart),
        "heap_bytes" => Operation::Constant(Literal::HeapBytes),
        "wait_interrupt!" => Operation::WaitForInterrupt,
        "exit!" => Operation::Exit,
        other => unreachable!("acceptance rejects the routine `{other}`"),
    }
}
