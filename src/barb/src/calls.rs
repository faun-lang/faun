//! Which definitions call which: the call graph, the rounds it goes in, and
//! an order reading each definition after what it calls.
//!
//! A round is every definition that reaches every other through calls, so
//! one that calls itself, or several calling each other. Inlining copies a
//! definition into its callers only where that leaves no round without a
//! breaker, a definition kept whole; folding reads each definition after
//! what it calls, so a caller meets its callees' answers.

use super::facts::Recognised;
use super::index::Id;
use super::model::{Body, Expr, FnId};
use super::program::Program;

/// The definitions expanding a call of must not, so that expanding every
/// other one ends: in each round of calls, one that calls itself, and
/// enough of the rest that no way round is left among the others. Each of
/// the others can then be copied into its caller, which is how two
/// definitions calling each other become one that calls itself, and a call
/// of itself in tail position becomes a loop below.
pub(super) fn breakers(calls: &[Vec<FnId>]) -> Vec<bool> {
    let mut breaker = vec![false; calls.len()];
    for round in rounds(calls) {
        for &id in &round {
            if calls[id.index()].contains(&id) {
                breaker[id.index()] = true;
            }
        }
        if round.len() == 1 {
            continue;
        }
        // Among the rest, break each way round still left, one definition
        // at a time, until none is.
        loop {
            let left: Vec<Vec<FnId>> = calls
                .iter()
                .enumerate()
                .map(|(at, callees)| {
                    if breaker[at] || !round.contains(&FnId::at(at)) {
                        return Vec::new();
                    }
                    callees
                        .iter()
                        .copied()
                        .filter(|callee| round.contains(callee) && !breaker[callee.index()])
                        .collect()
                })
                .collect();
            let cycles: Vec<_> = rounds(&left)
                .into_iter()
                .filter(|within| within.len() > 1)
                .collect();
            if cycles.is_empty() {
                break;
            }
            for within in cycles {
                let first = within.iter().min().expect("a round has a member");
                breaker[first.index()] = true;
            }
        }
    }
    breaker
}

/// Which definitions call which, as [`Program::graph`] keeps it until one is
/// rewritten.
#[derive(Debug)]
pub(super) struct Graph {
    /// What each definition calls, once for each call.
    pub(super) calls: Vec<Vec<FnId>>,
    /// See [`rounds`].
    pub(super) rounds: Vec<Vec<FnId>>,
}

impl Graph {
    pub(super) fn of(program: &Program) -> Self {
        let calls = calls(program);
        let rounds = rounds(&calls);
        Self { calls, rounds }
    }

    /// Every definition, each after everything it calls, but for those
    /// calling each other, which come together in no particular order.
    pub(super) fn callees_first(&self) -> impl Iterator<Item = FnId> + '_ {
        self.rounds.iter().flatten().copied()
    }

    /// Which definitions can call themselves again before they answer: each
    /// in a round with others, and each calling itself.
    pub(super) fn recursive(&self) -> Vec<bool> {
        let mut recursive = vec![false; self.calls.len()];
        for round in &self.rounds {
            for &id in round {
                recursive[id.index()] = round.len() > 1 || self.calls[id.index()].contains(&id);
            }
        }
        recursive
    }

    /// Which definitions run a loop, their own or one they call, but for the
    /// operations that are `recognised`.
    pub(super) fn looping(&self, recognised: &Recognised) -> Vec<bool> {
        let mut looping = self.recursive();
        for &id in self.rounds.iter().flatten() {
            let calls = &self.calls[id.index()];
            looping[id.index()] = !recognised.is_recognised(id)
                && (looping[id.index()] || calls.iter().any(|&callee| looping[callee.index()]));
        }
        looping
    }

    /// Which definitions are pure: what they return is all they do, so a call
    /// may be shared, made later on only the paths that read its result, or left
    /// out where nothing does. A definition is pure where it is a recognized
    /// operation, or where it has a body and everything it calls is pure or in
    /// its own round. An external routine whose name ends in `!`, and anything
    /// reaching one, is not: the name of any other says that it does nothing
    /// but return.
    ///
    /// A pure call may never return. One that nothing reads is still not
    /// needed, as no pass over Barb replaces a read of a result by what is
    /// known of it. A definition named with `!` that reaches a recursion is not
    /// pure, though it reaches no routine, since a program may call one to stop
    /// there. Nor is one that returns a row and is not known to end: what
    /// reads only the length of a list reads nothing of a row, and would no
    /// longer wait for the loop that makes it.
    pub(super) fn pure(&self, program: &Program, recognised: &Recognised) -> Vec<bool> {
        let calls = &self.calls;
        let returns = std::cell::OnceCell::new();
        let rows = super::rows::holding(program);
        let row_returns = std::cell::OnceCell::new();
        let less = |id| passes_less(program, id);
        let may_stop = |id: FnId| {
            let function = program.function(id);
            // Fusion joins with `+` the names of definitions it found pure. A
            // lambda's name says where it is written: "lambda in main!".
            let name = program.name(function.name).split('+').next();
            let name = name.unwrap_or_default();
            let stops = name.contains('!') && !name.starts_with("lambda in ");
            let has_body = function.body().is_some();
            has_body
                && stops
                && !returns.get_or_init(|| self.returns(recognised, |_| false))[id.index()]
                || has_body
                    && !rows.is_empty()
                    && rows.contains(&function.result)
                    && !row_returns.get_or_init(|| self.returns(recognised, less))[id.index()]
        };
        let mut pure = vec![false; calls.len()];
        let mut within = vec![false; calls.len()];
        // Each round comes after every round it calls into.
        for round in &self.rounds {
            for id in round {
                within[id.index()] = true;
            }
            let clean = round.iter().all(|&id| {
                recognised.is_recognised(id)
                // A number checked as a list's length does nothing else.
                || super::split::as_length(program, id)
                || is_pure_routine(program, id)
                || (program.function(id).body().is_some()
                    && calls[id.index()]
                        .iter()
                        .all(|callee| within[callee.index()] || pure[callee.index()]))
            }) && !round.iter().any(|&id| may_stop(id));
            for id in round {
                within[id.index()] = false;
                pure[id.index()] = clean;
            }
        }
        pure
    }

    /// Which definitions are known to return whatever they are passed, given
    /// those that count something down at every call to themselves. One in a
    /// round with others is not known to, however it recurses.
    pub(super) fn returns(
        &self,
        recognised: &Recognised,
        counts_down: impl Fn(FnId) -> bool,
    ) -> Vec<bool> {
        let recursive = self.recursive();
        let mut returns = vec![false; self.calls.len()];
        for &id in self.rounds.iter().flatten() {
            let at = id.index();
            returns[at] = recognised.is_recognised(id)
                || (!recursive[at] || counts_down(id))
                    && self.calls[at]
                        .iter()
                        .all(|&callee| callee == id || returns[callee.index()]);
        }
        returns
    }
}

/// Whether some parameter of `id` is passed a part of what it was at every
/// call `id` makes of itself, so that it ends.
fn passes_less(program: &Program, id: FnId) -> bool {
    let arity = program.params(id).len();
    let mut less = vec![true; arity];
    let mut locals = (0..arity).map(|at| Some((at, false))).collect();
    if let Some(body) = program.function(id).body() {
        keep_less(program, id, body, &mut locals, &mut less);
    }
    less.contains(&true)
}

/// Clear in `less` each parameter that a call of `id` in `body` passes
/// anything but a part of it. `locals` says which parameter each local is,
/// or with `true` is a part of.
fn keep_less(
    program: &Program,
    id: FnId,
    body: Body,
    locals: &mut Vec<Option<(usize, bool)>>,
    less: &mut [bool],
) {
    let outer = locals.len();
    let bindings = program.bindings(body.bindings).iter().copied();
    for expr in bindings.chain([body.tail]) {
        match program.expr(expr) {
            Expr::Call(callee, args) if callee == id => {
                for (at, arg) in program.atoms(args).iter().enumerate() {
                    less[at] &= locals[arg.0.index()] == Some((at, true));
                }
            }
            Expr::Match(on, arms) => {
                let part = locals[on.0.index()].map(|(at, _)| (at, true));
                let level = locals.len();
                for arm in program.arms(arms) {
                    locals.resize(level + program.fields(arm.ctor).len(), part);
                    keep_less(program, id, arm.body, locals, less);
                    locals.truncate(level);
                }
            }
            _ => {}
        }
        locals.push(None);
    }
    locals.truncate(outer);
}

fn is_pure_routine(program: &Program, id: FnId) -> bool {
    program.function(id).provider().is_some_and(|provider| {
        let name = program.name(provider);
        !name.ends_with('!') && name != super::split::TOO_LONG
    })
}

/// The rounds that calls make, each after every round it calls into, given
/// the functions each function calls.
///
/// A round is a strongly connected component: each function in it reaches
/// every other through calls. A function in no cycle of calls is a round
/// alone. Finding them all takes one walk over the calls.
#[must_use]
pub fn rounds<I: Id>(calls: &[Vec<I>]) -> Vec<Vec<I>> {
    let mut state = Rounds {
        calls,
        reached: vec![usize::MAX; calls.len()],
        lowest: vec![usize::MAX; calls.len()],
        within: vec![false; calls.len()],
        stack: Vec::new(),
        next: 0,
        components: Vec::new(),
    };
    for at in 0..calls.len() {
        if state.reached[at] == usize::MAX {
            state.walk(I::at(at));
        }
    }
    state.components
}

/// Tarjan's walk, with its own stack rather than the machine's: a program
/// may call deeper than there is room to recurse.
struct Rounds<'a, I> {
    calls: &'a [Vec<I>],
    /// When each function was first reached, and the earliest anything it
    /// reaches was.
    reached: Vec<usize>,
    lowest: Vec<usize>,
    /// Which are on the stack, since only those can close a round.
    within: Vec<bool>,
    stack: Vec<I>,
    next: usize,
    components: Vec<Vec<I>>,
}

impl<I: Id> Rounds<'_, I> {
    fn walk(&mut self, from: I) {
        // Where the walk is, and which call out of it comes next.
        let mut going = vec![(from, 0)];
        self.enter(from);

        while let Some(&mut (at, ref mut step)) = going.last_mut() {
            let called = self.calls[at.index()].get(*step).copied();
            *step += 1;
            let Some(called) = called else {
                going.pop();
                self.close(at);
                if let Some(&mut (before, _)) = going.last_mut() {
                    self.lowest[before.index()] =
                        self.lowest[before.index()].min(self.lowest[at.index()]);
                }
                continue;
            };
            if self.reached[called.index()] == usize::MAX {
                self.enter(called);
                going.push((called, 0));
            } else if self.within[called.index()] {
                self.lowest[at.index()] = self.lowest[at.index()].min(self.reached[called.index()]);
            }
        }
    }

    fn enter(&mut self, at: I) {
        self.reached[at.index()] = self.next;
        self.lowest[at.index()] = self.next;
        self.next += 1;
        self.within[at.index()] = true;
        self.stack.push(at);
    }

    /// A function reaching no further back than itself is where a round
    /// ends, and everything above it on the stack is in that round.
    fn close(&mut self, at: I) {
        if self.lowest[at.index()] != self.reached[at.index()] {
            return;
        }
        let mut round = Vec::new();
        while let Some(member) = self.stack.pop() {
            self.within[member.index()] = false;
            round.push(member);
            if member.index() == at.index() {
                break;
            }
        }
        // In the order they were written.
        round.sort_unstable_by_key(|member| member.index());
        self.components.push(round);
    }
}

/// Which definitions each one calls.
fn calls(program: &Program) -> Vec<Vec<FnId>> {
    // Scan bindings in place. Only matches need a stack, shared across
    // definitions. Resume the enclosing body after visiting its arms so
    // calls (including duplicates) stay in the same order as walk::within.
    let expressions = |body: Body| {
        program
            .bindings(body.bindings)
            .iter()
            .copied()
            .chain([body.tail])
    };
    let mut pending = Vec::new();
    program
        .functions()
        .iter()
        .map(|function| {
            let mut calls = Vec::new();
            if let Some(body) = function.body() {
                pending.push(expressions(body));
            }
            while let Some(mut rest) = pending.pop() {
                while let Some(id) = rest.next() {
                    match program.expr(id) {
                        Expr::Call(called, _) => calls.push(called),
                        Expr::Match(_, arms) => {
                            pending.push(rest);
                            for arm in program.arms(arms).iter().rev() {
                                pending.push(expressions(arm.body));
                            }
                            break;
                        }
                        _ => {}
                    }
                }
            }
            calls
        })
        .collect()
}
