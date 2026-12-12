use faun_machine::ir::{Class, Program};
use faun_machine::targets::Target;
use faun_mos6502_sim65::Mos6502Sim65;

/// Raw acceptance enforces the native convention, but the compilation
/// wrappers fit a program to it first.
#[test]
fn prepare_fits_programs_to_native_convention() {
    use faun_machine::programs::abi;
    for p in [
        abi::function(4, 1),
        abi::function(5, 1),
        abi::function(0, 2),
        abi::pointer_pair(),
        abi::region(abi::Transfer::If, 3),
        abi::region(abi::Transfer::LoopState, 3),
        abi::region(abi::Transfer::LoopResults, 3),
    ] {
        let prepared = Mos6502Sim65.prepare(&p).unwrap();
        Mos6502Sim65.accepts(&prepared).unwrap();
        Mos6502Sim65.compile_machine_ir(&p).unwrap();
    }
}

#[test]
fn runtime_naturals_compile_below_half_of_memory() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 42);
        let natural = b.convert(Class::Natural, value);
        let result = b.convert(Class::Word, natural);
        b.ret(&[result]);
    });
    Mos6502Sim65.compile_machine_ir(&p).unwrap();
}

/// An object's address is even wherever it is, so data past `$8000`, and a
/// heap past it, can contain naturals.
#[test]
fn compiles_naturals_past_half_of_memory() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let far = b.data(&vec![1; 0x7000]);
        let at = b.address_of(far);
        let byte = b.load(
            faun_machine::ir::Width::Byte,
            at,
            faun_machine::ir::Offset::Bytes(0),
        );
        let natural = b.convert(Class::Natural, byte);
        let doubled = b.binary(faun_machine::ir::Binary::Add, natural, natural);
        let result = b.convert(Class::Word, doubled);
        b.ret(&[result]);
    });
    Mos6502Sim65.compile_machine_ir(&p).unwrap();
}
