//! A deliberately small, bounded schedule over machine IR.
//!
//! Lowering answers one question at a time -- what a value can be, what a
//! constructor is, what a routine reads -- and a tier that answers one
//! question at a time writes things a tier reading the whole program would
//! not. Recognising those here keeps lowering saying one thing per place,
//! and keeps every target from finding the same shapes out for itself.
//!
//! Each stage runs at most once, in this order. Nothing here is a fixed
//! point, and nothing here changes what a program means.
//!
//! Preparation for a target runs the schedule again once legalization has
//! written the runtime: its offsets are arithmetic on sizes known before the
//! program runs, which only then is at a width the program says.

use std::borrow::Cow;

use super::{Program, Watch, common, prune, simplify};

/// The most times branches are threaded through what decides them.
const THREADS: usize = 4;

/// The narrowest word of a machine whose loops of a few known rounds are
/// written out.
const UNROLLING_WORD: u16 = 32;

/// Rewrite a validated program: simplify lowering's shapes, share repeated
/// scalar calculations within each region, then drop what nothing reads.
///
/// Validation must precede this: a pass reads a program as structurally
/// sound and says nothing useful about one that is not. Values, instructions
/// and regions are renumbered, so nothing held across this call names the
/// same thing afterwards. Data, globals, names and function IDs do.
#[must_use]
pub fn optimize(program: &Program) -> Program {
    optimize_lowering(program, None, None, &mut |_, _| {})
}

/// [`optimize`], for a program just lowered for a target whose word is
/// `word_bits` wide, which no layout says yet.
#[must_use]
pub fn optimize_lowered(program: &Program, word_bits: u16) -> Program {
    optimize_lowering(program, Some(word_bits), None, &mut |_, _| {})
}

#[derive(Clone, Copy)]
pub(crate) enum Optimization {
    Unspecified,
    Lowered {
        word_bits: u16,
    },
    Legalized {
        constant_division_bits: u16,
        software_division: bool,
    },
}

pub(crate) fn optimize_lowering(
    program: &Program,
    word: Option<u16>,
    sequence_limit: Option<u64>,
    watch: Watch<'_>,
) -> Program {
    let optimization = word.map_or(Optimization::Unspecified, |word_bits| {
        Optimization::Lowered { word_bits }
    });
    let limited =
        sequence_limit.and_then(|most| super::unbuilt_joins::limit_lengths(program, most));
    let program = limited.as_ref().unwrap_or(program);
    watch("unbuilt-joins", program);
    let fronted = super::fronts::fronts(program, word, sequence_limit);
    watch("fronts", &fronted);
    let wide = word.is_some_and(|word_bits| word_bits >= UNROLLING_WORD);
    let fronted = wide
        .then(|| super::agreed::agreed_params(&fronted))
        .flatten()
        .map_or(fronted, Cow::Owned);
    watch("agreed-params", &fronted);
    let reduced = reduce(&fronted, word, optimization, &mut *watch);
    // A loop is weighed as it will run, without what reducing it removes.
    // Rounds written out cost their size, which a small machine cannot
    // spare.
    let ranged = wide.then(|| super::in_range::in_range(&reduced)).flatten();
    watch("in-range", ranged.as_ref().unwrap_or(&reduced));
    let written = wide
        .then(|| super::called_loops::called_loops(ranged.as_ref().unwrap_or(&reduced)))
        .flatten()
        .or(ranged);
    watch("called-loops", written.as_ref().unwrap_or(&reduced));
    let unrolled = wide
        .then(|| super::unroll::unroll(written.as_ref().unwrap_or(&reduced)))
        .flatten()
        .or(written);
    watch("unroll", unrolled.as_ref().unwrap_or(&reduced));
    let reduced = unrolled.map_or(reduced, |unrolled| {
        reduce(&unrolled, word, optimization, &mut |_, _| {})
    });
    watch("reduce", &reduced);
    report_unused(&reduced);
    reduced
}

/// `fronted` without the work it repeats or never reads.
fn reduce(
    fronted: &Program,
    word: Option<u16>,
    optimization: Optimization,
    watch: Watch<'_>,
) -> Program {
    let simplified = simplify::simplify(fronted, optimization);
    watch("simplify", &simplified);
    let simplified = steady_words(simplified, word, &mut *watch);
    let shared = common::common(simplified);
    watch("common", &shared);
    // What a loop's rounds work out alike is worked out before it.
    let shared = word
        .filter(|&word_bits| word_bits >= UNROLLING_WORD)
        .and_then(|word_bits| super::hoist::hoist(&shared, word_bits))
        .map_or(shared, |hoisted| common::common(prune(&hoisted)));
    watch("hoist", &shared);
    let shared = super::counters::prefix::remove(&shared).unwrap_or(shared);
    // What a call hands back unchanged is read from what was passed.
    let shared = super::echoes::forward_echoes(&shared).unwrap_or(shared);
    watch("echoes", &shared);
    let pruned = prune(&shared);
    watch("prune", &pruned);
    // What a function or a loop passes only to itself goes.
    let pruned = super::unread_params::unread_params(&pruned).map_or(pruned, |cut| prune(&cut));
    watch("unread-params", &pruned);
    // What an arm builds only to be appended goes straight after the list.
    let pruned = super::append_arms::append_arms(&pruned).map_or(pruned, |onto| prune(&onto));
    watch("append-arms", &pruned);
    // Simplifying first lays bare a float's order for this to read, and
    // the thresholds it becomes bound what a branch answers.
    let pruned =
        simplify::simplify_orders(&pruned, optimization).map_or(pruned, |ordered| prune(&ordered));
    watch("orders", &pruned);
    branches(pruned, word, &mut *watch)
}

/// Each branch answered where an earlier one decided it, and what a branch
/// finds read as narrow as it proves.
fn branches(pruned: Program, word: Option<u16>, watch: Watch<'_>) -> Program {
    // A branch on what one before it answered is taken in its arms, which
    // leaves the answers unread. Taking one can put another right after
    // what decides it, so this is done again, a few times at most.
    let pruned = match word {
        Some(word_bits) => {
            // What only one arm reads no longer stands between two branches.
            let mut pruned = pruned;
            super::sink::sink(&mut pruned);
            prune(&super::merge_ifs(&pruned, usize::MAX, word_bits))
        }
        None => pruned,
    };
    watch("join-ifs", &pruned);
    let mut pruned = pruned;
    for _ in 0..THREADS {
        let Some(threaded) = super::thread::thread(&pruned) else {
            break;
        };
        pruned = prune(&threaded);
    }
    watch("thread", &pruned);
    // A natural a branch found small is a number in the arm it took.
    let pruned = match word {
        Some(word_bits) => super::guarded_naturals::guarded_naturals(&pruned, word_bits)
            .map_or(pruned, |narrowed| prune(&narrowed)),
        _ => pruned,
    };
    watch("guarded-naturals", &pruned);
    // A branch's results are held as narrow as what its arms answer.
    let pruned = super::branch_bounds::narrow_branches(&pruned, word)
        .map_or(pruned, |narrowed| prune(&narrowed));
    watch("branch-bounds", &pruned);
    // A chain of tests of one value is asked as one test.
    let pruned = super::chain::chains(&pruned).map_or(pruned, |chained| prune(&chained));
    watch("chains", &pruned);
    // A test of a clamp against a number it cannot answer is of the value.
    let pruned =
        super::select_compare::select_compares(&pruned).map_or(pruned, |folded| prune(&folded));
    watch("select-compares", &pruned);
    // What only some paths read of an element is read on those.
    let pruned = word
        .and_then(|word_bits| super::late_fields::late_fields(&pruned, word_bits))
        .unwrap_or(pruned);
    watch("late-fields", &pruned);
    pruned
}

/// Converts a natural a loop carries unchanged to a word once before the
/// loop, when the target word is known.
fn steady_words(program: Program, word: Option<u16>, watch: Watch<'_>) -> Program {
    let Some(word_bits) = word else {
        return program;
    };
    let steadied = super::steady_words::steady_words(program, word_bits);
    watch("steady-words", &steadied);
    // A sum only asked whether it is a small index is one of words.
    let summed = super::index_sums::index_sums(&steadied, word_bits).unwrap_or(steadied);
    watch("index-sums", &summed);
    summed
}

/// A legalized program with each parameter and result that is one constant
/// read as it, and the parameters nothing reads any more taken out.
pub(crate) fn settle_constants(program: Program) -> Program {
    let Some(agreed) = super::agreed(&program) else {
        return program;
    };
    let agreed = prune(&agreed);
    super::unread_params::unread_params(&agreed).unwrap_or(agreed)
}

pub(crate) fn optimize_runtime(
    program: &Program,
    constant_division_bits: u16,
    software_division: bool,
    word_bits: u16,
    transfers: usize,
    watch: Watch<'_>,
) -> Program {
    let optimization = Optimization::Legalized {
        constant_division_bits,
        software_division,
    };
    // Expose unchanged loop inputs before folding what reads a constant one
    // and sharing expressions such as a row offset.
    let steadied = super::steady_if_needed(program);
    let steadied = steadied.as_ref().unwrap_or(program);
    watch("steady", steadied);
    let read = super::unread_params::unread_params(steadied);
    let read = read.as_ref().unwrap_or(steadied);
    watch("late-unread", read);
    // Legalization has already lowered the buffer operations fronts matches.
    let simplified = simplify::simplify(read, optimization);
    watch("final-simplify", &simplified);
    let shared = common::common(simplified);
    watch("final-common", &shared);
    // Legalization can test the same natural's tag to compute a sum and
    // again to release its operands. Merge before pruning the dead tests.
    let mut merged = super::merge_ifs(&shared, transfers, word_bits);
    watch("final-merge-ifs", &merged);
    super::sink::sink(&mut merged);
    merged
}

pub(crate) fn prune_runtime(merged: &Program, watch: Watch<'_>) -> Program {
    let pruned = prune(merged);
    watch("final-prune", &pruned);
    report_unused(&pruned);
    pruned
}

/// In a build with debug assertions, say on standard error how many values
/// pruning left that nothing reads. None is expected, so a count is a pass
/// gone wrong, but not one that makes a program wrong: it is reported, and
/// the tests that read standard error fail, where a panic would stop work
/// on something else.
fn report_unused(pruned: &Program) {
    if !cfg!(debug_assertions) {
        return;
    }
    let unused = super::residue::unused_values(pruned);
    if unused != 0 {
        eprintln!("compiler check: pruning left {unused} values that nothing reads");
    }
}
