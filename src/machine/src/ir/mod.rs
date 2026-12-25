//! The machine IR. Names no register, syscall, instruction set, or word
//! width until representation is legalized. Programs containing target-sized
//! data then record a checked [`Layout`] obligation.
//!
//! It decides:
//!
//! - Representation: the form each value takes, and the width it needs
//! - Ownership: where a value is retained and released, and when storage is
//!   unique enough to be reused in place
//! - Layout: what is data, what is global, and what an offset means
//! - Function signatures: arity, and the class of each parameter and result
//!
//! Defined and external functions share IDs and [`Op::Call`]. Signatures
//! describe classes and [`Returns`]; bodies alone own parameter values.
//! External declarations are not a provider catalog: targets check symbol
//! availability and ABI before emitting calls.
//!
//! It does not decide:
//!
//! - Which values live in registers and which in memory
//! - Calling conventions, stacks, and frames
//! - Instruction selection and encoding
//! - The target's word size, and what its platform provides
//!
//! Instructions live in one flat array, and everything of variable length --
//! operand lists, the regions a construct holds -- is a range into a pool
//! beside it. Nothing about an instruction is boxed or owned, so replacing
//! one is a store and a pass over them is a linear scan.
//!
//! Control flow is nested and never flattened to blocks and jumps:
//!
//! - Structure lowers to jumps in about fifteen lines. The reverse needs a
//!   Relooper, which emscripten and LLVM's wasm backend each carry.
//! - Regions take parameters, so a loop stays the tail call it was written
//!   as and no target reconstructs one.
//! - A region's instructions are contiguous, so walking one stays sequential
//!   where a graph of blocks would scatter.
//!
//! A word constant is 64 bits of pattern, not a signed number:
//!
//! - `-1` and `u64::MAX` describe the same 64-bit pattern.
//! - Signedness picks `div` against `idiv` and `jb` against `jl`, so it
//!   belongs to operations. LLVM dropped signed and unsigned integer types;
//!   wasm never had them.
//!
//! Unbounded naturals are different: [`Class::Natural`] and
//! [`Op::NaturalConstant`] retain arbitrary precision. A target must either
//! implement that representation or reject it, never select its word size.
//!
//! # Code organization
//!
//! - `model`: operations, regions, declarations, IDs, and their small methods.
//! - `program`: [`Program`], its pools, queries, and construction entry points.
//! - `builder`: [`Builder`], the temporary state for scoped region construction.
//! - Other modules own named algorithms: validation, evaluation, lowering,
//!   and legalization. Ordinary program queries and mutations stay with the
//!   owning type rather than being split into read and write modules.
//!
//! Barb follows the same split. Public types are re-exported here; the file
//! layout is not part of the public API.

mod accumulate;
mod accumulators;
mod agreed;
mod append_arms;
mod arithmetic;
mod arm_sums;
pub mod block;
mod bounds;
mod branch_bounds;
mod builder;
pub mod byte_lanes;
mod cell;
pub mod census;
mod chain;
mod choices;
mod claims;
mod common;
mod contract;
mod counters;
mod data_layout;
mod definitions;
mod digits;
mod echoes;
#[cfg(any(test, feature = "test-support"))]
pub mod evaluate;
mod fit;
mod float_reads;
mod frame;
mod frame_calls;
mod fronts;
mod guarded_naturals;
mod high_products;
mod hoist;
mod in_range;
mod inactive;
mod index_sums;
mod joined_loads;
mod late_release;
mod late_steps;
mod layout;
mod legalize;
mod long_digits;
mod lower;
mod merge_ifs;
mod model;
pub mod natural;
mod optimize;
mod ownership;
mod packing;
mod pretty;
mod program;
mod prune;
mod region;
mod remainders;
mod reserved;
mod residue;
mod reuse;
mod rewrite;
mod rotate;
mod select_compare;
mod selects;
mod sequence;
mod shifts;
mod short_calls;
mod signed_words;
mod simplify;
mod sink;
mod split;
mod statics;
mod steady;
mod steady_words;
mod sums;
mod tail;
mod thread;
mod types;
mod unbuilt_joins;
mod uniqueness;
mod unnest_joins;
mod unread_params;
mod unroll;
mod validate;
mod whole_rounds;
pub mod word_rotates;
mod words;

pub use accumulate::accumulate;
pub(crate) use accumulate::accumulate_if_needed;
pub(crate) use agreed::agreed;
pub use bounds::{conversions_taking_nothing, nonzero_divisors};
pub use builder::Builder;
pub use choices::choose;
pub(crate) use choices::choose_if_needed;
pub(crate) use claims::insert as insert_claims;
pub use claims::place as place_claims;
pub(crate) use common::common;
pub use contract::{Contract, Effects, Frequency, Passing};
pub(crate) use counters::bases::hoist_bases;
pub use counters::counters;
pub(crate) use counters::{carry_addresses, counters_owned};
pub use data_layout::{
    Action, ActionKind, FunctionReport, Held, Kept, ListForm, MemoryEffect, Passed, Report,
    StorageSite, TypeLayout,
};
pub(crate) use fit::fit_if_needed;
pub use fit::{Budget, fit};
pub use float_reads::float_reads;
pub use frame::{Alignment, FRAME_LIMIT, FrameLayout, Slot};
pub(crate) use frame_calls::pass_in_frames;
pub use high_products::expand_high_products;
pub(crate) use joined_loads::join_loads;
pub(crate) use late_release::late_releases;
pub(crate) use late_steps::late_steps;
pub use layout::Layout;
pub use legalize::legalize;
pub(crate) use legalize::legalize_reporting;
pub use lower::barb_target;
pub use lower::lower;
pub(crate) use lower::lower_reporting;
#[cfg(test)]
pub(crate) use lower::{built, lower_built};
pub use merge_ifs::merge_ifs;
pub use model::{
    At, Binary, BufferMove, BufferPosition, BufferSlice, Class, ConcatFormat, DataId, Definition,
    Direction, Exit, Function, FunctionId, Holds, Known, KnownId, KnownLeaf, KnownLeaves, Line,
    Offset, Op, Origin, Range, Region, RegionId, Relation, Returns, ShapeId, Span, Termination,
    Terminator, Type, TypeId, ValueId, Width, WordWidth,
};
pub(crate) use optimize::{
    Lowered, Optimization, Pass, optimize_lowering, pass_names, report_unused, rewritten, run,
    settle_constants, swept,
};
pub use optimize::{optimize, optimize_lowered};
pub use pretty::{Detail, Rendering};
pub use program::Program;
pub(crate) use prune::{prune, undefine_uncalled};
pub use remainders::remainders;
pub(crate) use remainders::remainders_if_needed;
pub use residue::Residue;
pub(crate) use rewrite::drop_unwritten;
pub use rotate::rotate;
pub use selects::expand_selects;
pub use shifts::RegisterShifts;
pub(crate) use shifts::expand_shifts;
pub(crate) use simplify::simplify;
pub(crate) use sink::sink;
pub use split::split;
pub(crate) use split::split_owned;
pub use steady::steady;
pub(crate) use steady::steady_if_needed;
pub use validate::validate;
pub(crate) use validate::validate_between_passes;

/// Receives the name of each pass and the program it produced.
pub type Watch<'a> = &'a mut dyn FnMut(&'static str, &Program);

#[cfg(test)]
mod agreed_tests;
#[cfg(test)]
mod append_arms_tests;
#[cfg(test)]
mod arithmetic_tests;
#[cfg(test)]
mod arm_sums_tests;
#[cfg(test)]
mod block_tests;
#[cfg(test)]
mod bounds_tests;
#[cfg(test)]
mod builder_tests;
#[cfg(test)]
mod choices_tests;
#[cfg(test)]
mod claims_tests;
#[cfg(test)]
mod common_tests;
#[cfg(test)]
mod contract_tests;
#[cfg(test)]
mod cost_tests;
#[cfg(test)]
mod counters_tests;
#[cfg(test)]
mod external_tests;
#[cfg(test)]
mod fit_tests;
#[cfg(test)]
mod flow_tests;
#[cfg(test)]
mod frame_tests;
#[cfg(test)]
mod guarded_naturals_tests;
#[cfg(test)]
mod hoist_tests;
#[cfg(test)]
mod in_range_tests;
#[cfg(test)]
mod interpreter_tests;
#[cfg(test)]
mod late_steps_tests;
#[cfg(test)]
mod legalize_tests;
#[cfg(test)]
mod lent_tests;
#[cfg(test)]
mod long_digits_tests;
#[cfg(test)]
mod merge_ifs_tests;
#[cfg(test)]
mod natural_tests;
#[cfg(test)]
mod optimize_tests;
#[cfg(test)]
mod ownership_tests;
#[cfg(test)]
mod pretty_tests;
#[cfg(test)]
mod remainders_tests;
#[cfg(test)]
mod representation_tests;
#[cfg(test)]
mod residue_tests;
#[cfg(test)]
mod reuse_tests;
#[cfg(test)]
mod rotate_tests;
#[cfg(test)]
mod select_tests;
#[cfg(test)]
mod short_calls_tests;
#[cfg(test)]
mod signed_words_tests;
#[cfg(test)]
mod split_tests;
#[cfg(test)]
mod steady_tests;
#[cfg(test)]
mod tail_tests;
#[cfg(test)]
mod test_support;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod types_tests;
#[cfg(test)]
mod unbuilt_joins_tests;
#[cfg(test)]
mod unread_params_tests;
#[cfg(test)]
mod unroll_tests;
#[cfg(test)]
mod validation_tests;
#[cfg(test)]
mod whole_rounds_tests;
#[cfg(test)]
mod zero_width_tests;

#[cfg(test)]
mod float_compare_tests;
#[cfg(test)]
mod float_reads_tests;
