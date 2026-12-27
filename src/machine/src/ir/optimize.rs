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
use crate::platform::Routines;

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

/// The facts about the target that the passes after lowering use. The program
/// itself has the size of a word.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lowered {
    /// The most elements that a list can have.
    pub(crate) longest_list: u64,
}

/// The size of a word in bits, if the target has room to trade code size for
/// speed.
fn ample_word(program: &Program) -> Option<u16> {
    let word = program.word().bits();
    (word >= UNROLLING_WORD).then_some(word)
}

/// Runs only for 64-bit words. The pieces are added one at a time, and there
/// the total length of several lists always fits in a word.
fn unnest_joins(program: Program) -> Program {
    rewritten(program, |p| {
        let is_wide = p.word().bits() == 64;
        is_wide.then(|| super::unnest_joins::unnest_joins(p))?
    })
}

const SHAPES: &[Pass<Lowered>] = &[
    ("unbuilt-joins", |program, machine| {
        rewritten(program, |p| {
            super::unbuilt_joins::limit_lengths(p, machine.longest_list)
        })
    }),
    ("unnest-joins", |program, _| unnest_joins(program)),
    ("fronts", |program, machine| {
        rewritten(program, |p| {
            super::fronts::fronts(p, p.word().bits(), machine.longest_list)
        })
    }),
];

/// The main passes. They first remove repeated and unread work in each region.
/// Then they resolve branches that an earlier branch decides, and narrow values
/// to the ranges that branches prove.
const REDUCTION: &[Pass<Lowered>] = &[
    ("simplify", |program, _| {
        simplify(&program, Optimization::Lowered)
    }),
    // If every arm of a branch computes the same sum or product, it is computed
    // before the branch.
    ("arm-sums", |program, _| {
        rewritten(program, |p| super::arm_sums::arm_sums(p, p.word().bits()))
    }),
    // A natural that a loop doesn't change is converted to a word before the
    // loop.
    ("steady-words", |program, _| {
        rewritten(program, |p| {
            super::steady_words::steady_words(p, p.word().bits())
        })
    }),
    // A sum only compared with a number is not added.
    ("word-sums", |program, _| {
        swept(program, |p| super::word_sums::word_sums(p, p.word().bits()))
    }),
    // A sum of naturals that is only compared with small numbers is computed in
    // a word.
    ("index-sums", |program, _| {
        rewritten(program, |p| {
            super::index_sums::index_sums(p, p.word().bits())
        })
    }),
    ("common", |program, _| common(program)),
    // Work that is the same in every round of a loop moves before the loop.
    ("hoist", |program, _| {
        rewritten(program, |p| {
            super::hoist::hoist(p, ample_word(p)?).map(|hoisted| common(prune(hoisted)))
        })
    }),
    ("prefixes", |program, _| {
        rewritten(program, super::counters::prefix::remove)
    }),
    // If a call returns an argument unchanged, the caller reads the argument
    // instead.
    ("echoes", |mut program, _| {
        super::echoes::forward_echoes(&mut program);
        program
    }),
    ("prune", |program, _| prune(program)),
    // Parameters that a function or a loop only passes to itself are removed.
    ("unread-params", |mut program, _| {
        if super::unread_params::unread_params(&mut program) {
            prune(program)
        } else {
            program
        }
    }),
    // If a branch builds a short list only to append it, each arm appends its
    // elements directly.
    ("append-arms", |program, _| {
        swept(program, super::append_arms::append_arms)
    }),
    // This simplifies first, which exposes how float comparisons order their
    // operands. The thresholds that it finds then bound the results of
    // branches.
    ("orders", |program, _| {
        swept(program, |p| {
            simplify::simplify_orders(p, Optimization::Lowered)
        })
    }),
    // Consecutive branches on the same condition become one branch, and results
    // passed between them are no longer read. Values that only one arm reads
    // are first moved into that arm, so that they don't separate two branches.
    ("join-ifs", |mut program, _| {
        super::sink::sink(&mut program);
        let word = program.word().bits();
        prune(rewritten(program, |p| {
            super::merge_if_needed(p, usize::MAX, word)
        }))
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
    ("guarded-naturals", |program, _| {
        swept(program, |p| {
            super::guarded_naturals::guarded_naturals(p, p.word().bits())
        })
    }),
    // A branch's results get the narrowest class that fits what its arms yield.
    ("branch-bounds", |program, _| {
        swept(program, |p| {
            super::branch_bounds::narrow_branches(p, p.word().bits())
        })
    }),
    // A chain of tests of one value becomes a single test.
    ("chains", |program, _| swept(program, super::chain::chains)),
    // Code that tests a count once for each of several elements first tests
    // whether the count is enough for all of them.
    ("whole-rounds", |program, _| {
        swept(program, |p| {
            ample_word(p)?;
            super::whole_rounds::ask_totals(p)
        })
    }),
    // A clamped value that is compared with a number is replaced by the value
    // before the clamp, if the clamp can't produce that number.
    ("select-compares", |program, _| {
        super::select_compare::select_compares(program)
    }),
];

/// Which passes of [`REDUCTION`] find enough work after writing out
/// calls and loops to run a second time.
fn repeat_after_writing_out(name: &str, word_bits: u16) -> bool {
    match name {
        "simplify" | "steady-words" | "common" | "prune" | "unread-params" | "join-ifs" => true,
        // On 32-bit targets, threading the newly adjacent branches
        // again saves tests. On 64-bit targets it rarely changes code.
        "thread" => word_bits == 32,
        _ => false,
    }
}

/// A pass that writes out some of a program's loops or calls, or returns `None`
/// if none is worth it.
type WriteOut = fn(&Program) -> Option<Program>;

/// These run after reduction, so that each one measures the code that will
/// really run.
const ROUNDS: [(&str, WriteOut); 3] = [
    ("in-range", super::in_range::in_range),
    ("short-calls", super::short_calls::short_calls),
    ("recurrence", super::recurrence::carry),
];

pub(crate) fn pass_names() -> impl Iterator<Item = &'static str> {
    let named = |passes: &'static [Pass<Lowered>]| passes.iter().map(|&(name, _)| name);
    named(SHAPES)
        .chain(named(REDUCTION))
        .chain(ROUNDS.map(|(name, _)| name))
        .chain([
            "flat-rows",
            "unroll",
            "reduce",
            "accumulate",
            "signed-words",
        ])
}

/// Optimizes a program that has been validated.
///
/// The passes assume that the program is well formed, so validate it first.
/// They renumber values, instructions and regions, so an ID of one of those is
/// not valid afterwards. The IDs of data, globals, names and functions stay the
/// same.
///
/// # Panics
/// If the program was lowered for a word of another size.
#[must_use]
pub fn optimize(program: &Program, word_bits: u16) -> Program {
    let machine = Lowered {
        longest_list: Routines::default().with_word(word_bits).longest_list(),
    };
    let mut program = program.clone();
    program
        .bind_word(super::WordWidth::new(word_bits))
        .unwrap_or_else(|error| panic!("optimized for another target: {error}"));
    reduced(program, machine, &mut |_, _| {})
}

#[derive(Clone, Copy)]
pub(crate) enum Optimization {
    Lowered,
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
        let fits = p.word().bits() == 64;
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
        if ample_word(&program).is_some()
            && let Some(written) = write_out(&program)
        {
            program = written;
            is_written_out = true;
        }
        watch(name, &program);
    }
    if program.word().bits() == 64
        && let Some(flat) = super::flat_rows::flatten(&program, machine.longest_list)
    {
        program = flat;
        is_written_out = true;
    }
    watch("flat-rows", &program);
    // A small inner dimension is still a counted builder until unrolling.
    if ample_word(&program).is_some()
        && let Some(written) = super::unroll::unroll(&program)
    {
        program = written;
        is_written_out = true;
    }
    watch("unroll", &program);
    if is_written_out {
        for (name, pass) in REDUCTION {
            if repeat_after_writing_out(name, program.word().bits()) {
                program = pass(program, &machine);
            }
        }
        // Unrolling a loop over a few pieces leaves one join for each piece.
        program = prune(unnest_joins(program));
    }
    super::drop_unwritten(&mut program);
    watch("reduce", &program);
    report_unused(&program);
    program
}

/// Replaces each parameter and result that is always the same constant in a
/// legalized program, and removes parameters that nothing reads any more.
pub(crate) fn settle_constants(mut program: Program) -> Program {
    if super::agreed(&mut program) {
        program = prune(program);
        if super::unread_params::unread_params(&mut program) {
            // Legalization can leave conversions of newly constant arguments.
            // Run them through the builder before discovering steady inputs.
            return super::rewrite::rebuild(&program, &mut Canonicalize);
        }
    }
    program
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

struct Canonicalize;

impl super::rewrite::Pass for Canonicalize {
    fn op(
        &mut self,
        _: &super::rewrite::Rebuild<'_>,
        _: &mut super::Builder,
        _: super::Op,
        _: &[super::ValueId],
    ) -> bool {
        false
    }
}
