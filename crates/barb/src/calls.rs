//! Which definitions call which: the call graph, the rounds it goes in, and
//! an order reading each definition after what it calls.
//!
//! A round is every definition that reaches every other through calls, so
//! one that calls itself, or several calling each other. Inlining copies a
//! definition into its callers only where that leaves no round without a
//! breaker, a definition kept whole; folding reads each definition after
//! what it calls, so a caller meets its callees' answers.

use super::facts::Recognised;
use super::model::{Body, Expr, FnId};
use super::program::Program;

/// The definitions expanding a call of must not, so that expanding every
/// other one ends: in each round of calls, one that calls itself, and
/// enough of the rest that no way round is left among the others. Each of
/// the others can then be copied into its caller, which is how two
/// definitions calling each other become one that calls itself, and a call
/// of itself in tail position becomes a loop below.
pub(super) fn breakers(program: &Program) -> Vec<bool> {
    breakers_in(&graph(program))
}

pub(super) fn breakers_in(calls: &[Vec<FnId>]) -> Vec<bool> {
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

/// Every definition, each after everything it calls, but for those calling
/// each other, which come together in no particular order.
pub(super) fn callees_first(program: &Program) -> Vec<FnId> {
    Graph::new(program).callees_first()
}

/// Which definitions are pure: what they answer is all they do, so one
/// whose answer nothing reads may go uncalled, and one called on a path
/// that does not read it need not be called there. A definition is pure
/// where it is answered as a recognized operation, or where it has a body
/// and everything it calls is pure or in its own round. An external
/// routine whose name ends in `!`, and anything reaching one, is not: the
/// name of any other says that it does nothing but answer. A pure call may
/// still fail to come back; leaving it uncalled only ever means less is done.
pub(super) fn pure(program: &Program, recognised: &Recognised) -> Vec<bool> {
    Graph::new(program).pure(recognised)
}

/// Reuse one partition while reading a fixed set of definitions. The
/// borrow ends before any rewrite can invalidate the graph.
pub(super) struct Graph<'a> {
    program: &'a Program,
    calls: Vec<Vec<FnId>>,
    rounds: Vec<Vec<FnId>>,
}

impl<'a> Graph<'a> {
    pub(super) fn new(program: &'a Program) -> Self {
        let calls = graph(program);
        let rounds = rounds(&calls);
        Self {
            program,
            calls,
            rounds,
        }
    }

    pub(super) fn callees_first(self) -> Vec<FnId> {
        self.rounds.into_iter().flatten().collect()
    }

    pub(super) fn recursive(&self) -> Vec<bool> {
        recursive_rounds(&self.calls, &self.rounds)
    }

    pub(super) fn pure(&self, recognised: &Recognised) -> Vec<bool> {
        let calls = &self.calls;
        let program = self.program;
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
            });
            for id in round {
                within[id.index()] = false;
                pure[id.index()] = clean;
            }
        }
        pure
    }
}

fn is_pure_routine(program: &Program, id: FnId) -> bool {
    program.function(id).provider().is_some_and(|provider| {
        let name = program.name(provider);
        !name.ends_with('!') && name != super::split::TOO_LONG
    })
}

/// Which definitions can call themselves again before they answer: each in
/// a round with others, and each calling itself.
pub(super) fn recursive_in(calls: &[Vec<FnId>]) -> Vec<bool> {
    recursive_rounds(calls, &rounds(calls))
}

fn recursive_rounds(calls: &[Vec<FnId>], components: &[Vec<FnId>]) -> Vec<bool> {
    let mut recursive = vec![false; calls.len()];
    for round in components {
        for &id in round {
            recursive[id.index()] = round.len() > 1 || calls[id.index()].contains(&id);
        }
    }
    recursive
}

/// The rounds a program's calls make: every definition in one reaches every
/// other in it, and comes back.
///
/// Which is what a strongly connected component is, so it is found the way
/// one is: a single walk that gives every definition a number as it is
/// first reached, and closes a round when it finds one that reaches no
/// further back than itself. Asking instead whether each definition reaches
/// each other was a search per pair, and the pairs are the square of the
/// program.
pub(super) fn rounds(calls: &[Vec<FnId>]) -> Vec<Vec<FnId>> {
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
            state.walk(FnId::at(at));
        }
    }
    state.components
}

/// The walk that finds them, with its own stack rather than the machine's:
/// a program may call deeper than there is room to recurse.
struct Rounds<'a> {
    calls: &'a [Vec<FnId>],
    /// When each definition was first reached, and the earliest anything it
    /// reaches was.
    reached: Vec<usize>,
    lowest: Vec<usize>,
    /// Which are on the stack, since only those can close a round.
    within: Vec<bool>,
    stack: Vec<FnId>,
    next: usize,
    components: Vec<Vec<FnId>>,
}

impl Rounds<'_> {
    fn walk(&mut self, from: FnId) {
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

    fn enter(&mut self, at: FnId) {
        self.reached[at.index()] = self.next;
        self.lowest[at.index()] = self.next;
        self.next += 1;
        self.within[at.index()] = true;
        self.stack.push(at);
    }

    /// A definition reaching no further back than itself is where a round
    /// ends, and everything above it on the stack is in that round.
    fn close(&mut self, at: FnId) {
        if self.lowest[at.index()] != self.reached[at.index()] {
            return;
        }
        let mut round = Vec::new();
        while let Some(member) = self.stack.pop() {
            self.within[member.index()] = false;
            round.push(member);
            if member == at {
                break;
            }
        }
        // In the order they were written.
        round.sort_unstable_by_key(|member| member.index());
        self.components.push(round);
    }
}

/// Which definitions each one calls.
pub(super) fn graph(program: &Program) -> Vec<Vec<FnId>> {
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
