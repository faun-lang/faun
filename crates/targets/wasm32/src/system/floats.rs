//! Each binary64 routine is one of wasm's `f64` instructions, on patterns
//! held as `f64` where only these routines read them.

use barb::float::Operation;
use faun_machine::platform::WideFloat;

use crate::lower::Site;

pub(super) const ADD: WideFloat = WideFloat::Operation(Operation::Add);
pub(super) const SUB: WideFloat = WideFloat::Operation(Operation::Sub);
pub(super) const MUL: WideFloat = WideFloat::Operation(Operation::Mul);
pub(super) const DIV: WideFloat = WideFloat::Operation(Operation::Div);
pub(super) const SQRT: WideFloat = WideFloat::Operation(Operation::Sqrt);
pub(super) const NOT_ABOVE: WideFloat = WideFloat::NotAbove;

pub(super) fn add(site: &mut Site) {
    site.float(ADD);
}

pub(super) fn sub(site: &mut Site) {
    site.float(SUB);
}

pub(super) fn mul(site: &mut Site) {
    site.float(MUL);
}

pub(super) fn div(site: &mut Site) {
    site.float(DIV);
}

pub(super) fn sqrt(site: &mut Site) {
    site.float(SQRT);
}

/// True when unordered or the first is at most the second.
pub(super) fn not_above(site: &mut Site) {
    site.float(NOT_ABOVE);
}
