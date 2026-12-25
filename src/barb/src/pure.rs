//! Find the functions whose calls have no visible effect.

use std::cell::OnceCell;

use super::calls::Graph;
use super::model::FnId;
use super::program::Program;
use super::recognised::Recognised;

/// The pure functions of a program.
///
/// A call to a pure function does nothing but return a value. It can be shared,
/// moved to where its result is used, or removed if nothing uses the result. A
/// function that calls `print!`, directly or through others, is not pure.
///
/// A pure function can still loop forever, unless its name has a `!`. A function
/// such as `wait!` that may never return is not pure, because a program may call
/// it in order to stop there.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Pure(Vec<bool>);

impl Pure {
    pub(super) fn of(program: &Program) -> Self {
        let recognised = program.recognised();
        let graph = program.graph();
        let stops = Stops {
            program,
            recognised: &recognised,
            graph: &graph,
            returns: OnceCell::new(),
        };
        let mut pure = Self(vec![false; program.functions().len()]);
        // Functions that call each other form one round, and are pure together or
        // not at all. The functions that a round calls are in earlier rounds.
        // Assume that a round is pure, then remove it if a member is not.
        for round in &graph.rounds {
            for &id in round {
                pure.insert(id);
            }
            let is_pure = |&id: &FnId| {
                let calls_pure = || {
                    let mut calls = graph.calls[id.index()].iter();
                    calls.all(|&called| pure.contains(called))
                };
                (recognised.is_recognised(id)
                    || super::split::as_length(program, id)
                    || is_pure_routine(program, id)
                    || program.function(id).body().is_some() && calls_pure())
                    && !stops.on_purpose(id)
            };
            if !round.iter().all(is_pure) {
                for &id in round {
                    pure.0[id.index()] = false;
                }
            }
        }
        pure
    }

    /// Whether `id` is pure. A function declared since the program was searched
    /// is not, unless it was [inserted](Self::insert).
    pub(super) fn contains(&self, id: FnId) -> bool {
        self.0.get(id.index()) == Some(&true)
    }

    /// Record that a function declared since the program was searched is pure.
    pub(super) fn insert(&mut self, id: FnId) {
        let at = id.index();
        if self.0.len() <= at {
            self.0.resize(at + 1, false);
        }
        self.0[at] = true;
    }
}

/// Whether `id` is implemented outside the program and has no `!` at the end of
/// its name. The routine that reports a list as too long is not pure either.
fn is_pure_routine(program: &Program, id: FnId) -> bool {
    program.function(id).provider().is_some_and(|provider| {
        let name = program.name(provider);
        !name.ends_with('!') && name != super::split::TOO_LONG
    })
}

struct Stops<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    graph: &'a Graph,
    /// Few programs need this, so it is found on first use.
    returns: OnceCell<Vec<bool>>,
}

impl Stops<'_> {
    /// Whether `id` has a `!` in its name and may never return.
    fn on_purpose(&self, id: FnId) -> bool {
        let function = self.program.function(id);
        // Fusing `f` and `g` makes a function named `f+g`. The name of a lambda
        // says where it is written, as in `lambda in main!`.
        let name = self.program.name(function.name).split('+').next();
        let name = name.unwrap_or_default();
        function.body().is_some()
            && name.contains('!')
            && !name.starts_with("lambda in ")
            && !self.returns()[id.index()]
    }

    fn returns(&self) -> &[bool] {
        let returns = || self.graph.returns(self.recognised, |_| false);
        self.returns.get_or_init(returns)
    }
}
