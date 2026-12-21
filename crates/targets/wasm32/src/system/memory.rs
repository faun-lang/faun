//! Memory grows by wasm's pages, which the program asks for as it needs
//! them.

use crate::lower::Site;

pub(super) fn grow(site: &mut Site) {
    site.grow();
}
