//! `peek8!` to `poke32!` each read or write one register once, at its own
//! width.

use faun_machine::ir::Width;
use faun_thumb::Site;

pub(super) fn peek8(site: &mut Site) {
    site.load(Width::Byte);
}

pub(super) fn peek16(site: &mut Site) {
    site.load(Width::Bits16);
}

pub(super) fn peek32(site: &mut Site) {
    site.load(Width::Word);
}

pub(super) fn poke8(site: &mut Site) {
    site.store(Width::Byte);
}

pub(super) fn poke16(site: &mut Site) {
    site.store(Width::Bits16);
}

pub(super) fn poke32(site: &mut Site) {
    site.store(Width::Word);
}
