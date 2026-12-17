//! The heap is the memory above the globals, which the image places.

use faun_thumb::{Literal, Site};

pub(super) fn heap_start(site: &mut Site) {
    site.literal(Literal::HeapStart);
}

pub(super) fn heap_bytes(site: &mut Site) {
    site.literal(Literal::HeapBytes);
}
