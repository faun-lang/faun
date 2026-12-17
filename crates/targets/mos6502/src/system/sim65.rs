//! sim65 handles a `jsr` to one of its hooks itself.

use crate::lower::Site;
use crate::{ARGC, ARGV, HOOK_READ, HOOK_WRITE};

pub(super) fn write(site: &mut Site) {
    site.stream(HOOK_WRITE);
}

pub(super) fn read(site: &mut Site) {
    site.stream(HOOK_READ);
}

pub(super) fn open(site: &mut Site) {
    site.open();
}

pub(super) fn close(site: &mut Site) {
    site.close();
}

/// The program asks the hook for its arguments as it starts, and keeps how
/// many there are and where their addresses are.
pub(super) fn argument_count(site: &mut Site) {
    site.pair(ARGC);
}

pub(super) fn argument_array(site: &mut Site) {
    site.pair(ARGV);
}
