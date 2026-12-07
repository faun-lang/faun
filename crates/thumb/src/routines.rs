//! The routines the code generator answers itself.

use crate::assembler::Literal;
use crate::select::Operation;
use faun_core::ir::{Class, Width};
use faun_core::platform::{Parameter, Returns, Routine};

/// `peek8!` to `poke32!`, each of which reads or writes one register once, at
/// its own width. A target lists those it offers in `provides`.
#[must_use]
pub fn register_routines() -> Vec<Routine> {
    let word = Parameter::Scalar(Class::Word);
    [
        ("8", Class::fixed(8)),
        ("16", Class::fixed(16)),
        ("32", Class::Word),
    ]
    .into_iter()
    .flat_map(|(bits, class)| {
        [
            register_routine(format!("peek{bits}!"), vec![word], Returns::Value(class)),
            register_routine(format!("poke{bits}!"), vec![word, word], Returns::Unit),
        ]
    })
    .collect()
}

/// The first argument is the host module's own token, so no program can
/// reach an address of its choosing.
const fn register_routine(name: String, parameters: Vec<Parameter>, returns: Returns) -> Routine {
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
        "exit!" => Operation::Exit,
        other => unreachable!("acceptance rejects the routine `{other}`"),
    }
}
