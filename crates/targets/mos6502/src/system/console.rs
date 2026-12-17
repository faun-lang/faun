//! The console exposes all its hardware through memory.

use crate::lower::Site;
use crate::nes::SHOW_FRAME;

/// Reads the byte exactly once.
pub(super) fn peek(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.load_absolute(at),
        None => site.load_through(),
    }
}

/// A store through a pointer reads the byte first, and several console
/// registers count reads, so only memory may be written through one.
pub(super) fn poke(site: &mut Site) {
    match site.known_address(site.operands()[0]) {
        Some(at) => site.store_absolute(at),
        None => site.store_through(),
    }
}

/// Waits for the cartridge's routine to show the next frame.
pub(super) fn frame_shown(site: &mut Site) {
    site.call(SHOW_FRAME);
}
