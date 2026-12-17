//! WASI says how many arguments there are at each count, and a program that
//! reads them has them written to its memory as it starts.

use crate::lower::Site;

pub(super) fn count(site: &mut Site) {
    site.argument_count();
}

/// Where the arguments' addresses are, which the program kept as it started.
pub(super) fn array(site: &mut Site) {
    site.argument_array();
}
