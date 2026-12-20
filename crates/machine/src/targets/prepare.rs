//! Fit machine IR to a target, then legalize and optimize it for emission.

use super::{CodeSpace, Target, accepts_layout};
use crate::ir::natural::{ReferenceCounts, WordAccess};
use crate::ir::{Layout, Program, RegisterShifts, Watch};

/// The passes [`Target::prepare`] runs, in order.
pub const PREPARATION_PASSES: [&str; 25] = [
    "shifts",
    "split",
    "fit",
    "merge-ifs",
    "fit-prune",
    "comparisons",
    "legalize",
    "high-products",
    "digit-shifts",
    "blocks",
    "frame-calls",
    "final-simplify",
    "steady",
    "final-common",
    "final-merge-ifs",
    "unpack-late",
    "joined-loads",
    "late-releases",
    "together",
    "final-prune",
    "choices",
    "remainders",
    "counters",
    "rotate",
    "byte-lanes",
];

pub(crate) fn prepare_watching<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    watch: Option<Watch<'_>>,
    report: Option<&mut crate::ir::Report>,
    census: Option<&mut Vec<String>>,
) -> Result<Program, String> {
    let local = watch.is_none();
    let watch: Watch<'_> = match watch {
        Some(watch) => watch,
        None => &mut |_, _| {},
    };
    let fitted = fit(target, program, watch)?;
    let legalized = legalize(target, &fitted, report)?;
    let legalized = if let Some(sites) = census {
        crate::ir::census::instrument(&legalized, sites)
    } else {
        legalized
    };
    watch("legalize", &legalized);
    let expanded = expand(target, legalized, watch);
    let expanded = frame_calls(target, expanded);
    watch("frame-calls", &expanded);
    let prepared = optimize(target, &expanded, watch, local);
    let prepared = if let Some(batch) = target.tuning().packed_bytes
        && target.instructions().select
    {
        crate::ir::byte_lanes::widen(prepared, batch)
    } else {
        prepared
    };
    watch("byte-lanes", &prepared);
    crate::ir::validate(&prepared).map_err(|error| format!("after preparing loops: {error}"))?;
    target.accepts(&prepared)?;
    Ok(prepared)
}

/// `program` with what `target` cannot hold in a word or pass at a boundary
/// rewritten, ready to legalize.
fn fit<T: Target + ?Sized>(
    target: &T,
    program: &Program,
    watch: Watch<'_>,
) -> Result<Program, String> {
    crate::ir::validate_between_passes(program)?;
    let layout = Layout {
        word_bits: target.word(),
    };
    accepts_layout(target.name(), layout, program)?;
    let (word, widest) = (target.word(), target.widest());
    let program = crate::ir::expand_shifts(program, word, widest, target.instructions().shifts);
    watch("shifts", &program);
    // Converting a small natural by its low word saves time and costs code.
    let quick = target.code_space() == CodeSpace::Ample;
    let program = crate::ir::split_owned(program, word, widest, quick);
    watch("split", &program);
    crate::ir::validate_between_passes(&program)
        .map_err(|error| format!("after splitting: {error}"))?;
    let program = crate::ir::fit_if_needed(&program, target.budget()).unwrap_or(program);
    watch("fit", &program);
    let program = crate::ir::merge_ifs(&program, target.budget().transfers(), target.word());
    watch("merge-ifs", &program);
    // Splitting and fitting leave work on naturals that nothing reads, which
    // legalizing would write as calls that stay.
    let program = crate::ir::prune(&program);
    watch("fit-prune", &program);
    let program = crate::ir::lower_word_comparisons(&program, target.word()).unwrap_or(program);
    watch("comparisons", &program);
    Ok(program)
}

fn legalize(
    target: &(impl Target + ?Sized),
    program: &Program,
    report: Option<&mut crate::ir::Report>,
) -> Result<Program, String> {
    let mut legalized = crate::ir::legalize_reporting(program, runtime_config(target), report)?;
    // Known word constants need the target width even without layout-dependent runtime objects.
    legalized.bind_layout(Layout {
        word_bits: target.word(),
    })?;
    Ok(legalized)
}

/// `prepared` with what `target` has no instruction for written out: a
/// product's high word, a shift of a natural's digits and block operations.
fn expand<T: Target + ?Sized>(target: &T, prepared: Program, watch: Watch<'_>) -> Program {
    // Targets without a double-width multiply use half-word products.
    let instructions = target.instructions();
    let prepared = if instructions.wide_product {
        prepared
    } else {
        crate::ir::expand_high_products(&prepared, target.word())
    };
    watch("high-products", &prepared);
    // Targets without register shifts move natural digits one bit at a time.
    let prepared = if instructions.shifts == RegisterShifts::Supported {
        prepared
    } else {
        let word = target.word();
        crate::ir::expand_shifts(&prepared, word, word, RegisterShifts::Unavailable)
    };
    watch("digit-shifts", &prepared);
    let mut prepared = prepared;
    crate::ir::block::expand_owned(
        &mut prepared,
        instructions.blocks,
        block_words(target),
        instructions.counts,
    );
    watch("blocks", &prepared);
    // Targets with no instruction that chooses write a select as a branch.
    if instructions.select {
        prepared
    } else {
        crate::ir::expand_selects(&prepared)
    }
}

/// `program` with what a call cannot answer in registers passed through a
/// block in the caller's frame, on a target that passes values in registers.
fn frame_calls(target: &(impl Target + ?Sized), program: Program) -> Program {
    let super::CallAbi::Registers { arguments, results } = target.call_abi() else {
        return program;
    };
    crate::ir::pass_in_frames(&program, arguments, results).unwrap_or(program)
}

fn optimize(
    target: &(impl Target + ?Sized),
    program: &Program,
    watch: Watch<'_>,
    local: bool,
) -> Program {
    let merged = crate::ir::optimize_runtime(
        program,
        target.tuning().constant_division_bits,
        target.tuning().software_division,
        target.word(),
        target.budget().transfers(),
        watch,
    );
    let widest = target.tuning().joined_reads;
    let merged = if widest >= 16 {
        crate::ir::join_loads(&merged, widest).unwrap_or(merged)
    } else {
        merged
    };
    watch("joined-loads", &merged);
    let merged = crate::ir::late_releases(&merged).unwrap_or(merged);
    watch("late-releases", &merged);
    // A loop stepping two counters up together carries one. The 6502's
    // loads take no index, so it carries addresses instead.
    let merged = if target.word() >= 32 {
        crate::ir::counters_together(&merged).unwrap_or(merged)
    } else {
        merged
    };
    watch("together", &merged);
    let passes = crate::ir::FinalPasses {
        choices: target.tuning().prefer_select && target.instructions().select,
        remainders: target.tuning().reuse_quotient,
        word: target.word(),
    };
    if local && let Some(output) = passes.run(&merged) {
        return output;
    }
    let pruned = crate::ir::prune_runtime(&merged, watch);
    finalize(target, pruned, watch)
}

fn finalize(target: &(impl Target + ?Sized), prepared: Program, watch: Watch<'_>) -> Program {
    let tuning = target.tuning();
    let prepared = if tuning.prefer_select && target.instructions().select {
        crate::ir::choose_if_needed(&prepared).unwrap_or(prepared)
    } else {
        prepared
    };
    watch("choices", &prepared);
    // Sharing a variable quotient in the digit runtime raises wasm32 fuel.
    let prepared = if tuning.reuse_quotient {
        crate::ir::remainders_if_needed(&prepared, target.word()).unwrap_or(prepared)
    } else {
        prepared
    };
    watch("remainders", &prepared);
    // A 16-bit machine decrements a count and tests it for zero in fewer
    // cycles than it compares two words: the NES `touch` kernel ran 11%
    // more cycles with one counter. Its loads take no index, so it carries
    // the address an index reaches, even past a single base.
    let prepared = if target.word() >= 32 {
        crate::ir::counters_owned(prepared)
    } else {
        crate::ir::carry_addresses(prepared)
    };
    watch("counters", &prepared);
    let prepared = crate::ir::rotate(&prepared);
    watch("rotate", &prepared);
    prepared
}

fn runtime_config(target: &(impl Target + ?Sized)) -> crate::ir::natural::Config {
    let instructions = target.instructions();
    let ample = target.code_space() == CodeSpace::Ample;
    crate::ir::natural::Config {
        word_bits: target.word(),
        heap: target.heap(),
        inline_small: ample,
        // The call for reference counts is smaller than the inline common case.
        reference_counts: if ample {
            ReferenceCounts::Inline
        } else {
            ReferenceCounts::Calls
        },
        join_routines: ample && target.budget().carries(6, 2),
        digit_runs: instructions.digit_runs,
        size_classes: ample,
        word_access: target.word_access(),
        blocks: instructions.blocks,
    }
}

fn block_words(target: &(impl Target + ?Sized)) -> crate::ir::block::Words {
    let word_bits = target.word();
    match target.word_access() {
        WordAccess::Anywhere => crate::ir::block::Words::Anywhere { word_bits },
        WordAccess::Aligned => crate::ir::block::Words::Aligned { word_bits },
    }
}
