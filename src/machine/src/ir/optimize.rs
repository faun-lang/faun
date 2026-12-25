//! The passes over machine IR that run right after lowering.
//!
//! Lowering handles one expression at a time, so it repeats work that is easy
//! to see when the whole program is available. These passes remove that work
//! once, for every target, and keep lowering simple.
//!
//! The passes run in the order of the tables below, and each stage runs at most
//! once. They don't repeat until nothing changes. None of them changes what a
//! program computes.
//!
//! Preparation for a target runs some of these passes again after legalization.
//! The runtime's code is only added then, and it computes offsets from sizes
//! that are known at compile time.

use super::{Program, Watch, common, prune, simplify};

/// The most times the `thread` pass runs.
const THREADS: usize = 4;

/// The narrowest word for which loops with a few known rounds are unrolled.
/// Unrolling makes the code larger, which a smaller machine has no room for.
const UNROLLING_WORD: u16 = 32;

/// A pass, with the name that a [`Watch`] receives. `M` describes the target
/// machine.
pub(crate) type Pass<M> = (&'static str, fn(Program, &M) -> Program);

pub(crate) fn run<M>(
    mut program: Program,
    machine: &M,
    passes: &[Pass<M>],
    watch: Watch<'_>,
) -> Program {
    for (name, pass) in passes {
        program = pass(program, machine);
        watch(name, &program);
    }
    program
}

/// Applies `rewrite`, which returns `None` if it changes nothing.
pub(crate) fn rewritten(
    program: Program,
    rewrite: impl FnOnce(&Program) -> Option<Program>,
) -> Program {
    rewrite(&program).unwrap_or(program)
}

/// Applies `rewrite` like [`rewritten`], and then removes values that nothing
/// reads any more.
pub(crate) fn swept(
    program: Program,
    rewrite: impl FnOnce(&Program) -> Option<Program>,
) -> Program {
    rewrite(&program).map_or(program, prune)
}

/// The facts about the target that the passes after lowering use.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Lowered {
    /// The width of the target's word. The program has no layout yet to give
    /// it.
    pub(crate) word: Option<u16>,
    pub(crate) longest_list: Option<u64>,
}

impl Lowered {
    /// Returns the word's width if the machine has room for larger, faster
    /// code.
    fn ample(&self) -> Option<u16> {
        self.word.filter(|&word_bits| word_bits >= UNROLLING_WORD)
    }

    fn optimization(&self) -> Optimization {
        self.word.map_or(Optimization::Unspecified, |word_bits| {
            Optimization::Lowered { word_bits }
        })
    }
}

/// Runs only for 64-bit words. The pieces are added one at a time, and there
/// the total length of several lists always fits in a word.
fn unnest_joins(program: Program, machine: &Lowered) -> Program {
    rewritten(program, |p| {
        let is_wide = machine.word == Some(64);
        is_wide.then(|| super::unnest_joins::unnest_joins(p))?
    })
}

const SHAPES: &[Pass<Lowered>] = &[
    ("unbuilt-joins", |program, machine| {
        rewritten(program, |p| {
            super::unbuilt_joins::limit_lengths(p, machine.longest_list?)
        })
    }),
    ("unnest-joins", unnest_joins),
    ("fronts", |program, machine| {
        rewritten(program, |p| {
            super::fronts::fronts(p, machine.word, machine.longest_list)
        })
    }),
];

/// The main passes. They first remove repeated and unread work in each region.
/// Then they resolve branches that an earlier branch decides, and narrow values
/// to the ranges that branches prove.
const REDUCTION: &[Pass<Lowered>] = &[
    ("simplify", |program, machine| {
        simplify(&program, machine.optimization())
    }),
    // If every arm of a branch computes the same sum or product, it is computed
    // before the branch.
    ("arm-sums", |program, machine| {
        rewritten(program, |p| super::arm_sums::arm_sums(p, machine.word?))
    }),
    // A natural that a loop doesn't change is converted to a word before the
    // loop.
    ("steady-words", |program, machine| {
        rewritten(program, |p| {
            super::steady_words::steady_words(p, machine.word?)
        })
    }),
    // A sum only compared with a number is not added.
    ("word-sums", |program, machine| {
        swept(program, |p| super::word_sums::word_sums(p, machine.word?))
    }),
    // A sum of naturals that is only compared with small numbers is computed in
    // a word.
    ("index-sums", |program, machine| {
        rewritten(program, |p| super::index_sums::index_sums(p, machine.word?))
    }),
    ("common", |program, _| common(program)),
    // Work that is the same in every round of a loop moves before the loop.
    ("hoist", |program, machine| {
        rewritten(program, |p| {
            super::hoist::hoist(p, machine.ample()?).map(|hoisted| common(prune(hoisted)))
        })
    }),
    ("prefixes", |program, _| {
        rewritten(program, super::counters::prefix::remove)
    }),
    // If a call returns an argument unchanged, the caller reads the argument
    // instead.
    ("echoes", |program, _| {
        rewritten(program, super::echoes::forward_echoes)
    }),
    ("prune", |program, _| prune(program)),
    // Parameters that a function or a loop only passes to itself are removed.
    ("unread-params", |program, _| {
        swept(program, super::unread_params::unread_params)
    }),
    // If a branch builds a short list only to append it, each arm appends its
    // elements directly.
    ("append-arms", |program, _| {
        swept(program, super::append_arms::append_arms)
    }),
    // This simplifies first, which exposes how float comparisons order their
    // operands. The thresholds that it finds then bound the results of
    // branches.
    ("orders", |program, machine| {
        swept(program, |p| {
            simplify::simplify_orders(p, machine.optimization())
        })
    }),
    // Consecutive branches on the same condition become one branch, and results
    // passed between them are no longer read. Values that only one arm reads
    // are first moved into that arm, so that they don't separate two branches.
    ("join-ifs", |mut program, machine| match machine.word {
        Some(word_bits) => {
            super::sink::sink(&mut program);
            prune(super::merge_ifs(&program, usize::MAX, word_bits))
        }
        None => program,
    }),
    // Resolving one branch can put another right after the branch that decides
    // it, so this pass repeats a few times.
    ("thread", |mut program, _| {
        for _ in 0..THREADS {
            let Some(threaded) = super::thread::thread(&program) else {
                break;
            };
            program = prune(threaded);
        }
        program
    }),
    // A natural that a branch found to be small is a plain number in that arm.
    ("guarded-naturals", |program, machine| {
        swept(program, |p| {
            super::guarded_naturals::guarded_naturals(p, machine.word?)
        })
    }),
    // A branch's results get the narrowest class that fits what its arms yield.
    ("branch-bounds", |program, machine| {
        swept(program, |p| {
            super::branch_bounds::narrow_branches(p, machine.word)
        })
    }),
    // A chain of tests of one value becomes a single test.
    ("chains", |program, _| swept(program, super::chain::chains)),
    // Code that tests a count once for each of several elements first tests
    // whether the count is enough for all of them.
    ("whole-rounds", |program, machine| {
        swept(program, |p| {
            machine.ample()?;
            super::whole_rounds::ask_totals(p)
        })
    }),
    // A clamped value that is compared with a number is replaced by the value
    // before the clamp, if the clamp can't produce that number.
    ("select-compares", |program, _| {
        swept(program, super::select_compare::select_compares)
    }),
];

/// The passes of [`REDUCTION`] that run again after loops are unrolled. The
/// others would find too little to be worth their time.
const AFTER_WRITING_OUT: [&str; 8] = [
    "simplify",
    "steady-words",
    "common",
    "prune",
    "unread-params",
    "join-ifs",
    "thread",
    "guarded-naturals",
];

/// A pass that writes out some of a program's loops or calls, or returns `None`
/// if none is worth it.
type WriteOut = fn(&Program) -> Option<Program>;

/// These run after reduction, so that each one measures the code that will
/// really run.
const ROUNDS: [(&str, WriteOut); 3] = [
    ("in-range", super::in_range::in_range),
    ("short-calls", super::short_calls::short_calls),
    ("unroll", super::unroll::unroll),
];

pub(crate) fn pass_names() -> impl Iterator<Item = &'static str> {
    let named = |passes: &'static [Pass<Lowered>]| passes.iter().map(|&(name, _)| name);
    named(SHAPES)
        .chain(named(REDUCTION))
        .chain(ROUNDS.map(|(name, _)| name))
        .chain(["reduce", "accumulate", "signed-words"])
}

/// Optimizes a program that has been validated.
///
/// The passes assume that the program is well formed, so validate it first.
/// They renumber values, instructions and regions, so an ID of one of those is
/// not valid afterwards. The IDs of data, globals, names and functions stay the
/// same.
#[must_use]
pub fn optimize(program: &Program) -> Program {
    reduced(program.clone(), Lowered::default(), &mut |_, _| {})
}

/// Does the same as [`optimize`] for a program that was just lowered for a
/// target with words of `word_bits` bits.
#[must_use]
pub fn optimize_lowered(program: &Program, word_bits: u16) -> Program {
    let machine = Lowered {
        word: Some(word_bits),
        longest_list: None,
    };
    reduced(program.clone(), machine, &mut |_, _| {})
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

pub(crate) fn optimize_lowering(program: Program, machine: Lowered, watch: Watch<'_>) -> Program {
    let reduced = reduced(program, machine, &mut *watch);
    let accumulated = rewritten(reduced, super::accumulate_if_needed);
    watch("accumulate", &accumulated);
    // This comes last because it writes each branch it finds twice.
    let in_words = rewritten(accumulated, |p| {
        let fits = machine.word == Some(64);
        let mut written = prune(fits.then(|| super::signed_words::signed_words(p))??);
        super::drop_unwritten(&mut written);
        Some(written)
    });
    watch("signed-words", &in_words);
    in_words
}

fn reduced(program: Program, machine: Lowered, watch: Watch<'_>) -> Program {
    let shaped = run(program, &machine, SHAPES, &mut *watch);
    let mut program = run(shaped, &machine, REDUCTION, &mut *watch);
    let mut is_written_out = false;
    for (name, write_out) in ROUNDS {
        if machine.ample().is_some()
            && let Some(written) = write_out(&program)
        {
            program = written;
            is_written_out = true;
        }
        watch(name, &program);
    }
    if is_written_out {
        for (name, pass) in REDUCTION {
            if AFTER_WRITING_OUT.contains(name) {
                program = pass(program, &machine);
            }
        }
        // Unrolling a loop over a few pieces leaves one join for each piece.
        program = prune(unnest_joins(program, &machine));
    }
    super::drop_unwritten(&mut program);
    watch("reduce", &program);
    report_unused(&program);
    program
}

/// Replaces each parameter and result that is always the same constant in a
/// legalized program, and removes parameters that nothing reads any more.
pub(crate) fn settle_constants(program: Program) -> Program {
    let Some(agreed) = super::agreed(&program) else {
        return program;
    };
    rewritten(prune(agreed), super::unread_params::unread_params)
}

/// Prints a message to standard error if pruning left values that nothing
/// reads. It only runs with debug assertions.
///
/// No such values are expected, so any count means that a pass has a bug. The
/// program is still correct, though. So this doesn't panic, which would stop
/// unrelated work. The tests that read standard error fail instead.
pub(crate) fn report_unused(pruned: &Program) {
    if !cfg!(debug_assertions) {
        return;
    }
    let unused = super::residue::unused_values(pruned);
    if unused != 0 {
        eprintln!("compiler check: pruning left {unused} values that nothing reads");
    }
}
