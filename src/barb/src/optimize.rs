//! A deliberately small, bounded schedule, not a fixed-point optimizer,
//! and what lowering for a target makes of what it leaves.

use super::split::CountedSequences;
use super::target::{ChainRelease, Recursions};
use std::cell::OnceCell;

use super::{
    Detail, Facts, FnId, HostRead, InlineLimits, Program, Rendering, ReturnedPiece, Target,
};

/// A program optimized for a target, with what is known of it there.
///
/// The facts are of this program as it stands, and it is never rewritten
/// again, so they are never of a program it was before.
#[derive(Clone, Debug)]
pub struct Optimized {
    program: Program,
    facts: Facts,
    floats: OnceCell<super::float_ranges::FloatRanges>,
}

impl Optimized {
    pub(super) const fn new(program: Program, facts: Facts) -> Self {
        Self {
            program,
            facts,
            floats: OnceCell::new(),
        }
    }

    /// The program, as lowering reads it.
    #[must_use]
    pub const fn program(&self) -> &Program {
        &self.program
    }

    /// What is known of the program on its target.
    #[must_use]
    pub const fn facts(&self) -> &Facts {
        &self.facts
    }

    /// Which result lists keep an argument’s buffer, including constructor fields.
    #[must_use]
    pub fn returned_pieces(&self, id: FnId) -> &[ReturnedPiece] {
        self.facts.returned_pieces(id)
    }

    /// Each call that has the host fill a list, and where it lands.
    #[must_use]
    pub fn host_reads(&self) -> Vec<HostRead> {
        super::filled::host_reads(&self.program, self.facts.recognised())
    }

    /// The magnitudes of floats, and which products' errors split
    /// exactly.
    #[must_use]
    pub fn float_ranges(&self) -> &super::float_ranges::FloatRanges {
        self.floats.get_or_init(|| {
            let bounds = |id| self.facts.expression_bounds(id);
            super::float_ranges::analyze(&self.program, self.facts.recognised(), &bounds)
        })
    }

    /// The whole program as text, with each recognized operation shown by its
    /// name.
    #[must_use]
    pub fn render(&self) -> String {
        self.program.render_with(Rendering {
            functions: None,
            detail: Detail::Operations(self),
        })
    }
}

/// Optimize `program` for `target`: check it, run the schedule below, make
/// what the target trades work for time on, and work out what is known of
/// what comes out.
///
/// Only what the target says of values from outside the program, how wide
/// its word is and how long a list can be is read of it. What is recognized
/// of a definition turns on its code alone.
///
/// # Panics
/// Where `program` is not a valid Barb program: what the frontend checks
/// first, so an error here is the frontend's mistake.
#[must_use]
pub fn optimize(program: Program, target: &Target) -> Optimized {
    optimize_watched(program, target, &mut |_, _| {})
}

/// Run [`optimize`] and lend each intermediate program to the observer.
/// The observer sees the passes before target lowering.
///
/// # Panics
/// Panics for invalid input, as [`optimize`] does.
#[must_use]
pub fn optimize_watched(
    mut program: Program,
    target: &Target,
    watch: &mut dyn FnMut(&'static str, &Program),
) -> Optimized {
    checked(&program);
    if !target.floats {
        program.leave_without_floats();
    }
    run(&mut program, Schedule::of(target), watch);
    lowered(program, target)
}

/// [`optimize`] without the schedule, for the tests of the tiers below,
/// which lower shapes the schedule would have rewritten.
#[cfg(any(test, feature = "test-support"))]
#[must_use]
pub(crate) fn unoptimized(program: Program, target: &Target) -> Optimized {
    checked(&program);
    lowered(program, target)
}

fn checked(program: &Program) {
    if let Err(error) = super::validate(program) {
        panic!("Barb program failed validation: {error}");
    }
}

/// `program` as the target lowers it, and what is known of it there: where
/// the target holds numbers narrowly, each counted walk split from a copy
/// passed only small numbers, and each family of lists of numbers a type of
/// its own.
fn lowered(program: Program, target: &Target) -> Optimized {
    let assumed = target.assumed();
    program.for_target(&assumed, target.counted())
}

type Pass = (&'static str, fn(&mut Program));

/// The passes a target chooses between.
#[derive(Clone, Copy)]
struct Schedule {
    sequences: CountedSequences,
    chains: ChainRelease,
    recursions: Recursions,
}

impl Schedule {
    /// What a target with a word of 32 bits or more chooses.
    const AMPLE: Self = Self {
        sequences: CountedSequences::Rewrite,
        chains: ChainRelease::Constant,
        recursions: Recursions::Unfolded,
    };

    fn of(target: &Target) -> Self {
        Self {
            sequences: target.counted().sequences,
            chains: target.chain_release(),
            recursions: target.recursions(),
        }
    }
}

// Sweep first so we never evaluate unreachable definitions, including
// examples next to an application. Recognition needs canonical bodies.
const REACHED: &[Pass] = &[
    ("sweep", super::sweep::sweep),
    ("canonical", super::canonical),
    ("pausing", super::pausing::split),
];

const RECOGNITION: &[Pass] = &[
    ("floats", super::floats::recognise),
    ("swap", super::swap::swaps),
    ("interchange", super::interchange::interchange),
    ("forward", super::forward::forward),
    ("descent", super::descent::descend),
];

const SIMPLIFICATION: &[Pass] = &[
    ("once", super::once::once),
    ("inline", |program| {
        super::normalize::inline_with_identities(program, InlineLimits::for_program(program));
    }),
    // Inlining strands definitions. Drop them before looking for walks
    // to fuse and again when simplifying has decided branches.
    ("after-inline", super::sweep::sweep),
    ("from-end", super::from_end::from_end),
    ("fuse", super::fuse::fuse),
    ("heads", super::head::heads),
    ("in-place", super::inplace::in_place),
    ("entered", super::entered::entered),
    ("simplify", super::normalize::simplify),
    ("after-simplify", super::sweep::sweep),
];

const LOOPS: &[Pass] = &[
    ("absorbing", super::absorbing::stop),
    ("invariants", super::lift::invariant::lift),
];

const SPECIALIZATION: &[Pass] = &[
    ("seed", super::seed::seed),
    ("positions", super::indexed::positions),
    ("constructions", super::unbuilt::constructions),
    ("specialize", super::specialize::specialize),
    ("unread", super::unread::unread),
];

const CLEANUP: &[Pass] = &[
    ("slices", slices),
    ("unreverse", super::reversed::unreversed),
    ("products", super::unpack::products),
    ("cleanup", super::cleanup::cleanup),
    ("inline-loops", super::normalize::inline_loops),
    // Rereading a match may write a fold in it twice, which hides the fold.
    ("carried", super::fuse::carried::carry),
    ("reread", super::normalize::reread),
    ("filled", super::filled::filled),
];

const LAST: &[Pass] = &[
    ("reclean", super::cleanup::cleanup),
    ("grouped", super::grouped::reduce),
    // Cleanup would move what this writes past the change it is for.
    ("vacate", super::vacate::vacate),
    ("rewritten", super::rewritten::rewritten),
    ("after-cleanup", super::sweep::sweep),
];

// Count callers only after sweeping unreachable definitions. Replacing a
// walk can make more definitions unreachable.
fn slices(program: &mut Program) {
    let runs = super::slice::slices(program);
    if !runs.is_empty() {
        super::fuse::runs(program, &runs);
        super::sweep::sweep(program);
    }
}

fn passes(schedule: Schedule) -> impl Iterator<Item = Pass> {
    let Schedule {
        sequences,
        chains,
        recursions,
    } = schedule;
    // What is recognized of a sequence must not be of a chain, so the
    // chains are found before any of it.
    let chains: Pass = (
        "chains",
        match chains {
            ChainRelease::Constant => super::chains::chains,
            ChainRelease::Linear => |_| {},
        },
    );
    let branches: Pass = (
        "branches",
        match sequences {
            CountedSequences::Preserve => super::fuse::branches::compact,
            CountedSequences::Rewrite => super::fuse::branches::fuse,
        },
    );
    let leaves: Pass = (
        "leaves",
        match recursions {
            Recursions::Unfolded => super::leaves::unfold,
            Recursions::Called => super::leaves::leaves,
        },
    );
    REACHED
        .iter()
        .copied()
        .chain([chains])
        .chain([RECOGNITION, SIMPLIFICATION].into_iter().flatten().copied())
        .chain([branches])
        .chain(
            [LOOPS, SPECIALIZATION, CLEANUP]
                .into_iter()
                .flatten()
                .copied(),
        )
        .chain([leaves])
        .chain(LAST.iter().copied())
}

/// Pass names in execution order, as reported by [`optimize_watched`].
pub fn pass_names() -> impl Iterator<Item = &'static str> {
    passes(Schedule::AMPLE).map(|(name, _)| name)
}

fn run(program: &mut Program, schedule: Schedule, watch: &mut dyn FnMut(&'static str, &Program)) {
    for (name, transform) in passes(schedule) {
        transform(program);
        watch(name, program);
    }
}

/// Run once on validated Barb. Cleanup rebuilds term pools, so discard
/// saved expression IDs and body handles. Declaration and constant IDs survive.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn schedule(program: &mut Program) {
    run(program, Schedule::AMPLE, &mut |_, _| {});
}
