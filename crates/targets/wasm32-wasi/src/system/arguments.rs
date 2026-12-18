//! WASI says how many arguments there are at each count, and a program that
//! reads them has them written to its memory as it starts.

use crate::lower::Site;

pub(super) fn count(site: &mut Site) {
    site.argument_count();
}

/// The byte at the second operand's place in the argument at the first's,
/// through the addresses the program kept as it started.
pub(super) fn byte(site: &mut Site) {
    site.argument_byte();
}
