//! Drop what nothing reads, move what one arm reads into that arm, and read a
//! list before it is written.
//!
//! ```text
//! dead = f(x)                          match on
//! once = g(x)                            A -> once = g(x); h(once)
//! match on                       =>      B -> x
//!   A -> h(once)
//!   B -> x
//!
//! longer = append(list, x)             size = length(list)
//! size = length(list)            =>    longer = append(list, x)
//! pair(longer, size)                   pair(longer, size)
//! ```
//!
//! A value that two arms read stays outside the match, even where a third does
//! not read it.
//!
//! A write reuses its list's buffer where it is the last use of the list, and
//! otherwise copies it. So the reads that follow a write move before it, with
//! what they need. They stay where one of them is observable, needs the write or
//! writes the list itself, or where the body's tail reads the list, since the
//! write would copy anyway. A read may also keep the list in its result, and the
//! write copies then too. That is not checked, since moving the read costs
//! nothing.
//!
//! For the same reason a read of an element does not move into an arm past a
//! write to its list. Other work, such as a length, does: evaluating it on every
//! path can cost more than the copy.
//!
//! Only inert expressions are dropped or moved: a call that reaches an
//! observable routine stays, in its order, even where nothing reads it.
//! A recognized definition is copied as it is, since its code is what it is
//! recognized by.
//!
//! [`plan`] gives each binding of a body a [`Fate`], from the last to the first,
//! since how a local is read is known only after everything past it. [`order`]
//! puts the reads that stay before the writes. A write that sinks goes first in
//! its arm, whose reads are put before it when the pass runs again. [`write`]
//! builds new terms from the plan, with each alias replaced by what it names.

mod order;
mod plan;
mod reads;
mod write;

use plan::Planner;
use write::Writer;

use super::Program;
use super::index::index;
use super::program::FunctionBody;

index!(Position);

/// Where an expression stands in its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Site {
    Binding(Position),
    /// After every binding.
    Tail,
}

/// An arm of the match at `site`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ArmOf {
    site: Site,
    arm: usize,
}

/// What becomes of a binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fate {
    Dropped,
    /// Moved to the start of the one arm that reads it.
    Sunk(ArmOf),
    Kept,
}

pub(super) fn cleanup(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut planner = Planner::new(program, &recognised);
    let mut writer = Writer::new(program);
    let mut bodies = vec![];
    // Definitions that the entry does not reach need new terms too, since the
    // old ones go.
    for id in program.function_ids() {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let body = if recognised.is_recognised(id) {
            writer.copy(body)
        } else {
            let arity = program.params(id).len();
            writer.definition(planner.definition(body, arity), arity)
        };
        bodies.push(FunctionBody::new(id, body));
    }
    program.replace_terms(writer.finish(), bodies);
}
