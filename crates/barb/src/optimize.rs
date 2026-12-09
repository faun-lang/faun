//! A deliberately small, bounded schedule, not a fixed-point optimizer,
//! and what lowering for a target makes of what it leaves.

use std::cell::OnceCell;

use super::{
    DestinationCall, DestinationResult, Facts, FnId, InlineLimits, Program, ReturnedPiece, Target,
};

/// A program optimized for a target, with what is known of it there.
///
/// The facts are of this program as it stands, and it is never rewritten
/// again, so they are never of a program it was before.
#[derive(Clone, Debug)]
pub struct Optimized {
    program: Program,
    facts: Facts,
    storage: OnceCell<super::pieces::ResultStorage>,
}

impl Optimized {
    pub(super) const fn new(program: Program, facts: Facts) -> Self {
        Self {
            program,
            facts,
            storage: OnceCell::new(),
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
        &self.result_storage().pieces[id.index()]
    }

    /// Fresh storage reachable through each result path, with its dependencies.
    #[must_use]
    pub fn destination_results(&self, id: FnId) -> &[DestinationResult] {
        &self.result_storage().destinations.results[id.index()]
    }

    /// Destination candidates and escape witnesses in their callers.
    #[must_use]
    pub fn destination_calls(&self) -> &[DestinationCall] {
        &self.result_storage().destinations.calls
    }

    fn result_storage(&self) -> &super::pieces::ResultStorage {
        self.storage
            .get_or_init(|| super::pieces::result_storage(&self.program, &self.facts))
    }

    /// The program in text, each definition recognized as an operation
    /// shown as that operation, with what is known of it.
    #[must_use]
    pub fn render(&self) -> String {
        self.program.render_analyzed(&self.facts)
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
pub fn optimize(mut program: Program, target: &Target) -> Optimized {
    checked(&program);
    schedule(&mut program);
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

/// The schedule [`optimize`] runs on a validated program, reading no target.
///
/// Validation must precede this: laws and evaluation must not hide a
/// malformed definition. A definition may never come back; a pass may leave
/// out pure work nothing needs, and nothing else, as the module's rules say.
///
/// It runs once, in this order:
///
/// 1. Reachability sweep, so nothing the entry never reaches is worked on.
/// 2. Canonicalization: structural normalization of every body, before
///    anything is recognized. Float operations are then recognized by
///    their code.
/// 3. Elements swapped in a list read and replaced where they lie.
/// 4. Forward list construction.
/// 5. Descent over natural numbers.
/// 6. Closed calls lifted to constants of their own.
/// 7. Constants: each taking nothing and doing work is folded, left where
///    it runs at most once, or evaluated once in the entry and passed down.
/// 8. Helper inlining with arithmetic identities.
/// 9. Producer/consumer fusion.
/// 10. First-element demand specialization.
/// 11. List walks expressed through functional replacements.
/// 12. Bindings a match's answer waits behind sunk into the arms of the
///     match taking it apart.
/// 13. Simplification, including constant evaluation and identities.
/// 14. Lists built from nothing and put after another built at its end.
/// 15. Lists read only by position and length never built.
/// 16. Constructions passed only to a definition that takes them apart
///     passed as their fields.
/// 17. Specialization for known arguments, resimplifying changed
///     definitions.
/// 18. Parameters nothing reads passed the caller's own in place of what
///     was evaluated for them.
/// 19. Reachability sweep.
/// 20. Runs a walk copies from a list onto an accumulator counted as
///     parts of the list, with a sweep of the walks that replaces.
/// 21. Accumulators returned only reversed built forwards.
/// 22. Effect-safe cleanup.
///
/// Recognized induction equations are left intact. Cleanup removes aliases
/// and unused pure bindings while preserving observable calls. Inlining and
/// folding use fixed work budgets.
///
/// Cleanup rebuilds the term pools: discard saved expression IDs and body or
/// range handles. Declaration and constant IDs are preserved.
pub(crate) fn schedule(program: &mut Program) {
    // What the entry never reaches, as the expectations beside an
    // application, is not worked on: evaluated before the program runs,
    // an expectation's example can cost more than everything else.
    super::sweep::sweep(program);
    super::canonical(program);
    super::floats::recognise(program);
    super::swap::swaps(program);
    super::forward::forward(program);
    super::descent::descend(program);
    super::lift::lift(program);
    super::once::once(program);
    super::normalize::inline_with_identities(program, InlineLimits::default());
    super::fuse::fuse(program);
    super::head::heads(program);
    super::inplace::in_place(program);
    super::sink::sink(program);
    super::normalize::simplify(program);
    super::seed::seed(program);
    super::indexed::positions(program);
    super::unbuilt::constructions(program);
    super::specialize::specialize(program);
    super::unread::unread(program);
    super::sweep::sweep(program);
    // After the sweep, so a definition nothing reaches is no caller.
    if super::slice::slices(program) == super::slice::Slices::Written {
        super::sweep::sweep(program);
    }
    super::reversed::unreversed(program);
    super::cleanup::cleanup(program);
}
