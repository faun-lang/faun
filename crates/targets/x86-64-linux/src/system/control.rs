//! How a program ends and what it was run with.

use faun_machine::ir::Width;
use faun_x86_64::{Builder, VReg};

/// Ends the program with the status it is passed, as the entry's return
/// does.
pub(super) fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.exit(args[0]);
    args[0]
}

/// The start kept the address of the count.
pub(super) fn argument_count(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.argument_count()
}

/// The byte at the second operand's place in the argument at the first's.
/// The arguments' addresses follow the count, a word each.
pub(super) fn argument_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let array = builder.argument_array();
    let argument = builder.load_indexed(Width::Word, array, args[0], 3);
    builder.load_indexed(Width::Byte, argument, args[1], 0)
}
