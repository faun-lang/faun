//! The heap is the memory between the image or the globals and the frames,
//! which lowering splits.

use crate::lower::Site;

pub(super) fn heap_start(site: &mut Site) {
    site.heap_start();
}

pub(super) fn heap_bytes(site: &mut Site) {
    site.heap_bytes();
}
