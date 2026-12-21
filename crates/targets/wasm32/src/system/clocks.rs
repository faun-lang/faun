//! What WASI reads from outside the program: its clocks and its entropy.

use crate::lower::Site;

pub(super) fn clock(site: &mut Site) {
    site.clock();
}

/// Waits until a clock reaches a deadline.
pub(super) fn sleep(site: &mut Site) {
    site.sleep();
}

pub(super) fn random(site: &mut Site) {
    site.random();
}
