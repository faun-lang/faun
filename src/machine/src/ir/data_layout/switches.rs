pub(super) const FLAT_PRODUCTS: bool = true;
pub(super) const BY_VALUE_SUMS: bool = true;
pub(super) const PACK_ELEMENTS: bool = true;
pub(in crate::ir) const TAG_IN_ADDRESS: bool = true;
pub(super) const REGIONS: bool = true;
pub(super) const CELL_RUNS: bool = true;
pub(super) const BOUNDED_TEXT: bool = option_env!("FAUN_BOUNDED_TEXT").is_some();
