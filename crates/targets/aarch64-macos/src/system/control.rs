//! How a program ends, asks for memory and reads its arguments.

use super::Builder;
use faun_machine::ir::Width;
use faun_regalloc::registers::VReg;

const SYS_MMAP: u64 = 197;
const PROT_READ_WRITE: u64 = 3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x1002;

/// Ends the program with the status it is passed.
pub(super) fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.call(super::SYS_EXIT, &[args[0]])
}

/// Maps the bytes it is passed, anywhere, and returns their address or
/// `-errno`.
pub(super) fn grow(builder: &mut Builder, args: &[VReg]) -> VReg {
    let anywhere = builder.word(0);
    let protection = builder.word(PROT_READ_WRITE);
    let flags = builder.word(MAP_PRIVATE_ANONYMOUS);
    let no_file = builder.word(u64::MAX);
    let offset = builder.word(0);
    builder.checked_call(
        SYS_MMAP,
        &[anywhere, args[0], protection, flags, no_file, offset],
    )
}

pub(super) fn argument_count(builder: &mut Builder, _: &[VReg]) -> VReg {
    let kept = builder.arguments();
    builder.load(Width::Word, kept, 0)
}

/// The byte at the second operand's place in the argument at the first's,
/// whose addresses are in the vector the start kept after the count.
pub(super) fn argument_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let kept = builder.arguments();
    let array = builder.load(Width::Word, kept, 8);
    let argument = builder.load_indexed(Width::Word, array, args[0], 3);
    builder.load_indexed(Width::Byte, argument, args[1], 0)
}
