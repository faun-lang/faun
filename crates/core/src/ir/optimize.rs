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

use super::{Program, Watch, common, prune, simplify};

/// Rewrite a validated program: simplify lowering's shapes, share repeated
/// scalar calculations within each region, then drop what nothing reads.
///
/// Validation must precede this: a pass reads a program as structurally
/// sound and says nothing useful about one that is not. Values, instructions
/// and regions are renumbered, so nothing held across this call names the
/// same thing afterwards. Data, globals, names and function IDs do.
#[must_use]
pub fn optimize(program: &Program) -> Program {
    scheduled(program, None)
}

/// [`optimize`], for a program just lowered for a target whose word is
/// `word_bits` wide, which no layout says yet.
#[must_use]
pub fn optimize_lowered(program: &Program, word_bits: u16) -> Program {
    scheduled(program, Some(word_bits))
}

/// The name `watch` is given for the stage only a lowered program has.
pub(crate) const STEADY_WORDS: &str = "steady-words";

/// Merging runs of branches on one condition, for a target, after sharing
/// and before pruning: pruning then drops the tests merged away.
#[derive(Clone, Copy)]
pub(crate) struct Merging {
    pub name: &'static str,
    pub transfers: usize,
    pub word_bits: u16,
}

#[derive(Clone, Copy)]
pub(crate) enum Optimization {
    Unspecified,
    Lowered {
        word_bits: u16,
        sequence_limit: Option<u64>,
    },
    Legalized {
        constant_division_bits: u16,
    },
}

/// [`optimize`], passing each stage's name and result to `watch`: the four
/// stages as `names` has them, [`STEADY_WORDS`] where it runs, and the
/// merging where one is asked for.
#[must_use]
pub(crate) fn optimize_watched(
    program: &Program,
    optimization: Optimization,
    merging: Option<Merging>,
    names: [&'static str; 4],
    watch: Watch<'_>,
) -> Program {
    let (word, sequence_limit) = match optimization {
        Optimization::Lowered {
            word_bits,
            sequence_limit,
        } => (Some(word_bits), sequence_limit),
        _ => (None, None),
    };
    let fronted = super::fronts::fronts(program, word, sequence_limit);
    watch(names[0], &fronted);
    let simplified = simplify::simplify(&fronted, optimization);
    watch(names[1], &simplified);
    let simplified = match optimization {
        Optimization::Lowered { word_bits, .. } => {
            let steadied = super::steady_words::steady_words(&simplified, word_bits);
            watch(STEADY_WORDS, &steadied);
            steadied
        }
        _ => simplified,
    };
    let shared = common::common(&simplified);
    watch(names[2], &shared);
    let shared = match merging {
        Some(Merging {
            name,
            transfers,
            word_bits,
        }) => {
            let merged = super::merge_ifs(&shared, transfers, word_bits);
            watch(name, &merged);
            merged
        }
        None => shared,
    };
    let pruned = prune(&shared);
    watch(names[3], &pruned);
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

fn scheduled(program: &Program, lowered_for: Option<u16>) -> Program {
    let optimization = lowered_for.map_or(Optimization::Unspecified, |word_bits| {
        Optimization::Lowered {
            word_bits,
            sequence_limit: None,
        }
    });
    optimize_watched(program, optimization, None, [""; 4], &mut |_, _| {})
}
