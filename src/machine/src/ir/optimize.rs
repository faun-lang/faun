//! A deliberately small, bounded schedule over machine IR.
//!
//! Lowering answers one question at a time -- what a value can be, what a
//! constructor is, what a routine reads -- and a tier that answers one
//! question at a time writes things a tier reading the whole program would
//! not. Recognising those here keeps lowering saying one thing per place,
//! and keeps every target from finding the same shapes out for itself.
//!
//! Each stage runs at most once, in the order of the tables below. Nothing
//! here is a fixed point, and nothing here changes what a program means.
//!
//! Preparation for a target runs some of these passes again once
//! legalization has written the runtime: its offsets are arithmetic on sizes
//! known before the program runs, which only then is at a width the program
//! says.

use super::{Program, Watch, common, prune, simplify};

/// The most times branches are threaded through what decides them.
const THREADS: usize = 4;

/// The narrowest word of a machine whose loops of a few known rounds are
/// written out. Written out they cost their size, which a smaller machine
/// cannot spare.
const UNROLLING_WORD: u16 = 32;

/// The name a pass is watched by, and the pass. `M` is all it is told of the
/// machine.
pub(crate) type Pass<M> = (&'static str, fn(Program, &M) -> Program);

/// `program` after each of `passes`, in order.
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

/// `program` as `rewrite` leaves it, which answers nothing where it changes
/// nothing.
pub(crate) fn rewritten(
    program: Program,
    rewrite: impl FnOnce(&Program) -> Option<Program>,
) -> Program {
    rewrite(&program).unwrap_or(program)
}

/// [`rewritten`], without what the rewrite left unread.
pub(crate) fn swept(
    program: Program,
    rewrite: impl FnOnce(&Program) -> Option<Program>,
) -> Program {
    rewrite(&program).map_or(program, prune)
}

/// What the passes over a program just lowered are told of its target.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Lowered {
    /// How wide its word is, which no layout says yet.
    pub(crate) word: Option<u16>,
    pub(crate) longest_list: Option<u64>,
}

impl Lowered {
    /// The word of a machine that can spare code for time.
    fn ample(&self) -> Option<u16> {
        self.word.filter(|&word_bits| word_bits >= UNROLLING_WORD)
    }

    fn optimization(&self) -> Optimization {
        self.word.map_or(Optimization::Unspecified, |word_bits| {
            Optimization::Lowered { word_bits }
        })
    }
}

const SHAPES: &[Pass<Lowered>] = &[
    ("unbuilt-joins", |program, machine| {
        rewritten(program, |p| {
            super::unbuilt_joins::limit_lengths(p, machine.longest_list?)
        })
    }),
    ("fronts", |program, machine| {
        rewritten(program, |p| {
            super::fronts::fronts(p, machine.word, machine.longest_list)
        })
    }),
];

/// Each region without the work it repeats or never reads, then each branch
/// answered where an earlier one decided it, and what a branch finds read as
/// narrow as it proves.
const REDUCTION: &[Pass<Lowered>] = &[
    ("simplify", |program, machine| {
        simplify(&program, machine.optimization())
    }),
    // What every arm of a branch comes to is worked out before it.
    ("arm-sums", |program, machine| {
        rewritten(program, |p| super::arm_sums::arm_sums(p, machine.word?))
    }),
    // A natural a loop carries unchanged is converted to a word before it.
    ("steady-words", |program, machine| {
        rewritten(program, |p| {
            super::steady_words::steady_words(p, machine.word?)
        })
    }),
    // A sum only asked whether it is a small index is one of words.
    ("index-sums", |program, machine| {
        rewritten(program, |p| super::index_sums::index_sums(p, machine.word?))
    }),
    ("common", |program, _| common(program)),
    // What a loop's rounds work out alike is worked out before it.
    ("hoist", |program, machine| {
        rewritten(program, |p| {
            super::hoist::hoist(p, machine.ample()?).map(|hoisted| common(prune(hoisted)))
        })
    }),
    ("prefixes", |program, _| {
        rewritten(program, super::counters::prefix::remove)
    }),
    // What a call hands back unchanged is read from what was passed.
    ("echoes", |program, _| {
        rewritten(program, super::echoes::forward_echoes)
    }),
    ("prune", |program, _| prune(program)),
    // What a function or a loop passes only to itself goes.
    ("unread-params", |program, _| {
        swept(program, super::unread_params::unread_params)
    }),
    // What an arm builds only to be appended goes straight after the list.
    ("append-arms", |program, _| {
        swept(program, super::append_arms::append_arms)
    }),
    // Simplifying first lays bare a float's order for this to read, and
    // the thresholds it becomes bound what a branch answers.
    ("orders", |program, machine| {
        swept(program, |p| {
            simplify::simplify_orders(p, machine.optimization())
        })
    }),
    // A branch on what one before it answered is taken in its arms, which
    // leaves the answers unread. What only one arm reads is sunk into it
    // first, so that it no longer stands between two branches.
    ("join-ifs", |mut program, machine| match machine.word {
        Some(word_bits) => {
            super::sink::sink(&mut program);
            prune(super::merge_ifs(&program, usize::MAX, word_bits))
        }
        None => program,
    }),
    // Taking a branch can put another right after what decides it, so this
    // is done again, a few times at most.
    ("thread", |mut program, _| {
        for _ in 0..THREADS {
            let Some(threaded) = super::thread::thread(&program) else {
                break;
            };
            program = prune(threaded);
        }
        program
    }),
    // A natural a branch found small is a number in the arm it took.
    ("guarded-naturals", |program, machine| {
        swept(program, |p| {
            super::guarded_naturals::guarded_naturals(p, machine.word?)
        })
    }),
    // A branch's results are held as narrow as what its arms answer.
    ("branch-bounds", |program, machine| {
        swept(program, |p| {
            super::branch_bounds::narrow_branches(p, machine.word)
        })
    }),
    // A chain of tests of one value is asked as one test.
    ("chains", |program, _| swept(program, super::chain::chains)),
    // A test of a clamp against a number it cannot answer is of the value.
    ("select-compares", |program, _| {
        swept(program, super::select_compare::select_compares)
    }),
];

/// The passes of [`REDUCTION`] run again once loops are written out. The
/// others then find next to nothing for what they cost.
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

/// The program with some of its loops written out, if any pay for it.
type WriteOut = fn(&Program) -> Option<Program>;

/// The loops of a few known rounds, written out. Each is weighed as it will
/// run, once what reduction removes is gone.
const ROUNDS: [(&str, WriteOut); 3] = [
    ("in-range", super::in_range::in_range),
    ("called-loops", super::called_loops::called_loops),
    ("unroll", super::unroll::unroll),
];

/// The passes [`optimize_lowering`] runs, in order.
pub(crate) fn pass_names() -> impl Iterator<Item = &'static str> {
    let named = |passes: &'static [Pass<Lowered>]| passes.iter().map(|&(name, _)| name);
    named(SHAPES)
        .chain(named(REDUCTION))
        .chain(ROUNDS.map(|(name, _)| name))
        .chain(["reduce", "accumulate"])
}

/// Rewrite a validated program: simplify lowering's shapes, share repeated
/// scalar calculations within each region, then drop what nothing reads.
///
/// Validation must precede this: a pass reads a program as structurally
/// sound and says nothing useful about one that is not. Values, instructions
/// and regions are renumbered, so nothing held across this call names the
/// same thing afterwards. Data, globals, names and function IDs do.
#[must_use]
pub fn optimize(program: &Program) -> Program {
    reduced(program.clone(), Lowered::default(), &mut |_, _| {})
}

/// [`optimize`], for a program just lowered for a target whose word is
/// `word_bits` wide, which no layout says yet.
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
    accumulated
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
    // A sum only compared with a number is not added.
    let steadied =
        super::word_sums::word_sums(&steadied, word_bits).map_or(steadied, |apart| prune(&apart));
    watch("word-sums", &steadied);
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
    rewritten(prune(agreed), super::unread_params::unread_params)
}

/// In a build with debug assertions, say on standard error how many values
/// pruning left that nothing reads. None is expected, so a count is a pass
/// gone wrong, but not one that makes a program wrong: it is reported, and
/// the tests that read standard error fail, where a panic would stop work
/// on something else.
pub(crate) fn report_unused(pruned: &Program) {
    if !cfg!(debug_assertions) {
        return;
    }
    let unused = super::residue::unused_values(pruned);
    if unused != 0 {
        eprintln!("compiler check: pruning left {unused} values that nothing reads");
    }
}
