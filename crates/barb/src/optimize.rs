//! A deliberately small, bounded schedule, not a fixed-point optimizer,
//! and what lowering for a target makes of what it leaves.

use super::{Facts, InlineLimits, Program, Target};

/// A program optimized for a target, with what is known of it there.
///
/// The facts are of this program as it stands, and it is never rewritten
/// again, so they are never of a program it was before.
#[derive(Clone, Debug)]
pub struct Optimized {
    program: Program,
    facts: Facts,
}

impl Optimized {
    pub(super) const fn new(program: Program, facts: Facts) -> Self {
        Self { program, facts }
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
/// first, so a refusal here is the frontend's mistake.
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
        panic!("Barb refuses the program it was handed: {error}");
    }
}

/// `program` as the target lowers it, and what is known of it there: where
/// the target holds numbers narrowly, each counted walk split from a copy
/// handed only small numbers, and each family of lists of numbers a type of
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
///    anything is recognized, then again with what is. Float operations
///    are recognized by their code in between.
/// 3. Forward list construction.
/// 4. Descent over natural numbers.
/// 5. Closed calls lifted to constants of their own.
/// 6. Constants: each taking nothing and doing work is folded, left where
///    it runs at most once, or worked out once in the entry and handed down.
/// 7. Helper inlining with arithmetic identities.
/// 8. Producer/consumer fusion.
/// 9. First-element demand specialization.
/// 10. List walks expressed through functional replacements.
/// 11. Bindings a match's answer waits behind sunk into the arms of the
///     match taking it apart.
/// 12. Simplification, including constant evaluation and identities.
/// 13. Lists read only by position and length never built.
/// 14. Constructions handed only to a definition that takes them apart
///     handed as their fields.
/// 15. Specialization for known arguments, resimplifying changed
///     definitions.
/// 16. Joining recursive rounds through helper inlining.
/// 17. Parameters nothing reads handed the caller's own in place of what
///     was worked out for them.
/// 18. Reachability sweep.
/// 19. Effect-safe cleanup.
///
/// Recognized induction equations are left intact. Cleanup removes aliases
/// and unused pure bindings while preserving observable calls. Inlining and
/// folding use fixed work budgets.
///
/// Cleanup rebuilds the term pools: discard saved expression IDs and body or
/// range handles. Declaration and constant IDs are preserved.
pub(crate) fn schedule(program: &mut Program) {
    // What the entry never reaches, as the expectations beside an
    // application, is not worked on: worked out before the program runs,
    // an expectation's example can cost more than everything else.
    super::sweep::sweep(program);
    super::canonical(program);
    super::floats::recognise(program);
    super::structural(program);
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
    super::indexed::positions(program);
    super::unbuilt::constructions(program);
    super::specialize::specialize(program);
    super::normalize::join_rounds(program);
    super::unread::unread(program);
    super::sweep::sweep(program);
    super::cleanup::cleanup(program);
}
