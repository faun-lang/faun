//! How a program ends and what it was run with.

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

/// The arguments' addresses follow the count.
pub(super) fn argument_array(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.argument_array()
}
