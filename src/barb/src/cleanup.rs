//! Remove unused work, delay work that only one arm needs, and read lists before
//! changing them.
//!
//! ```text
//! unused = f(x)                        match on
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
//! In the first example, `unused` is removed and `g(x)` runs only when the match
//! takes `A`. If two arms read `once`, it stays where it is.
//!
//! In the second, `append` would have to copy the list, because `length` still
//! reads the old one afterwards. With `length` first, `append` can add `x` in
//! place. This is skipped when a read depends on the new list, or when the
//! body's result still uses the old one. It is also skipped when a read builds
//! another list, as in `concat("<", list)`. Machine IR writes a chain of such
//! calls into one buffer, and moving part of the chain would split it.
//!
//! The two rules can conflict. Suppose the first element of `list` is read before
//! the `append`, but only one arm after it uses the element. Moving the read into
//! that arm would make `append` copy the list, so the read stays in front. This
//! applies to `drop`, `take` and matches without calls. Any other call moves into
//! the arm, because it might be a loop over the whole list, such as `sum(list)`.
//!
//! Calls that print or have another visible effect are kept in their original
//! order. Functions that the compiler recognizes, such as `+` on `Nat`, are
//! copied unchanged so that it still recognizes them.
//!
//! For each body, [`plan`] chooses a [`Fate`] for every binding, working
//! backwards so that all uses of a binding are known when it is reached. [`order`]
//! then moves the reads, and [`mod@write`] builds the new body.
//!
//! An `append` that moves into an arm is put before the arm's own reads. The
//! optimizer runs this pass twice, and the second run moves those reads.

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

/// The place of an expression in its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Site {
    Binding(Position),
    /// The result of the body, evaluated after all the bindings.
    Tail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ArmOf {
    site: Site,
    arm: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fate {
    Dropped,
    /// Moved to the start of the only arm that uses it.
    Sunk(ArmOf),
    Kept,
}

pub(super) fn cleanup(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut planner = Planner::new(program, &recognised);
    let mut writer = Writer::new(program);
    let mut bodies = vec![];
    // This includes functions that the program never calls, because
    // `replace_terms` discards all the old terms.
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
