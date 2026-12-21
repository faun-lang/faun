//! A descriptor's bytes move where they lie, through WASI's vectors of
//! address and length.

use crate::lower::Site;

pub(super) fn write(site: &mut Site) {
    site.stream("fd_write");
}

pub(super) fn read(site: &mut Site) {
    site.stream("fd_read");
}

/// One `fd_write`, as the pieces are already its vectors.
pub(super) fn write_pieces(site: &mut Site) {
    site.write_pieces();
}

pub(super) fn size(site: &mut Site) {
    site.size();
}

/// Opens a name below the first directory the runner passes.
pub(super) fn open(site: &mut Site) {
    site.open();
}

pub(super) fn close(site: &mut Site) {
    site.close();
}
