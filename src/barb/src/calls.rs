//! The call graph: which functions call which.
//!
//! It is split into rounds. A round is a group of functions that all call each
//! other, directly or through one another, such as `is_even` and `is_odd`. A
//! function that isn't part of such a group is a round alone.

use super::index::Id;
use super::model::{Expr, FnId};
use super::program::Program;
use super::recognised::Recognised;

/// The functions that must not be inlined, so that inlining all the others comes
/// to an end.
///
/// These are the functions that call themselves, and enough of the others that
/// no cycle of calls is left without one. Of `is_even` and `is_odd`, one is
/// returned. Inlining the other into it makes a function that calls itself,
/// which can become a loop.
pub(super) fn breakers(graph: &Graph) -> Vec<bool> {
    let mut breaker: Vec<_> = graph
        .calls
        .iter()
        .enumerate()
        .map(|(at, calls)| calls.contains(&FnId::at(at)))
        .collect();
    // Removing functions can split a round but can't join two. Number each
    // mutual group locally, in declaration order, to keep the same tie break
    // without walking the whole program for every group.
    for group in graph.rounds.iter().filter(|group| group.len() > 1) {
        let mut left: Vec<Vec<_>> = group
            .iter()
            .map(|id| {
                if breaker[id.index()] {
                    return Vec::new();
                }
                graph.calls[id.index()]
                    .iter()
                    .filter_map(|callee| group.binary_search(callee).ok().map(FnId::at))
                    .collect()
            })
            .collect();
        loop {
            let mut changed = false;
            for cycle in rounds(&left).iter().filter(|cycle| cycle.len() > 1) {
                let first = cycle[0].index();
                breaker[group[first].index()] = true;
                left[first].clear();
                changed = true;
            }
            if !changed {
                break;
            }
        }
    }
    breaker
}

/// The calls between a program's functions. [`Program::graph`] keeps it until a
/// function changes.
#[derive(Debug)]
pub(super) struct Graph {
    /// The functions that each function calls. One that it calls twice is listed
    /// twice.
    pub(super) calls: Vec<Vec<FnId>>,
    /// The rounds, in the order that [`rounds`] returns them.
    pub(super) rounds: Vec<Vec<FnId>>,
}

impl Graph {
    pub(super) fn of(program: &Program) -> Self {
        let calls = calls(program);
        let rounds = rounds(&calls);
        Self { calls, rounds }
    }

    /// Every function, after all the functions that it calls. Functions in one round
    /// are next to each other, in the order they were declared.
    pub(super) fn callees_first(&self) -> impl Iterator<Item = FnId> + '_ {
        self.rounds.iter().flatten().copied()
    }

    /// Which functions can call themselves, directly or through other functions.
    pub(super) fn recursive(&self) -> Vec<bool> {
        let mut recursive = vec![false; self.calls.len()];
        for round in &self.rounds {
            for &id in round {
                recursive[id.index()] = round.len() > 1 || self.calls[id.index()].contains(&id);
            }
        }
        recursive
    }

    /// Which functions `entry` calls, directly or through other functions. It
    /// counts as one of them.
    pub(super) fn reached(&self, entry: FnId) -> Vec<bool> {
        let mut reached = vec![false; self.calls.len()];
        let mut waiting = vec![entry];
        while let Some(id) = waiting.pop() {
            if !std::mem::replace(&mut reached[id.index()], true) {
                waiting.extend(&self.calls[id.index()]);
            }
        }
        reached
    }

    /// Which functions run at most once each time the program runs `entry`.
    ///
    /// A function does if there is one call to it, in a function that runs at
    /// most once. A loop is a function that calls itself, so nothing in a loop
    /// runs at most once.
    pub(super) fn run_once(&self, entry: FnId) -> Vec<bool> {
        let reached = self.reached(entry);
        let mut calls_to = vec![0_usize; self.calls.len()];
        for (_, calls) in self.calls.iter().enumerate().filter(|&(at, _)| reached[at]) {
            for callee in calls {
                calls_to[callee.index()] += 1;
            }
        }
        let mut once = vec![false; self.calls.len()];
        let mut waiting = vec![entry];
        while let Some(id) = waiting.pop() {
            once[id.index()] = true;
            let calls = self.calls[id.index()].iter().copied();
            waiting
                .extend(calls.filter(|&callee| callee != entry && calls_to[callee.index()] == 1));
        }
        once
    }

    /// Which functions are known to return for any arguments. `counts_down` says
    /// whether a function that calls itself passes something smaller each time.
    ///
    /// Functions that call each other are never known to return.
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

/// The strongly connected components of a graph, such as the rounds of a call
/// graph. `calls` has the functions that each function calls.
///
/// Each round comes after the rounds that it calls into. This visits each call
/// once.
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
    let mut going = Vec::new();
    for at in 0..calls.len() {
        if state.reached[at] == usize::MAX {
            state.walk(I::at(at), &mut going);
        }
    }
    state.components
}

/// Tarjan's algorithm. It isn't recursive, because a long chain of calls in a
/// program would overflow the compiler's stack.
struct Rounds<'a, I> {
    calls: &'a [Vec<I>],
    /// The position of each function in the order they were reached, or
    /// `usize::MAX` if it hasn't been.
    reached: Vec<usize>,
    /// The lowest position of a function on the stack that each one can reach.
    lowest: Vec<usize>,
    /// Which functions are on the stack.
    within: Vec<bool>,
    stack: Vec<I>,
    next: usize,
    components: Vec<Vec<I>>,
}

impl<I: Id> Rounds<'_, I> {
    fn walk(&mut self, from: I, going: &mut Vec<(I, usize)>) {
        // The functions being visited, each with the index of its next call.
        going.push((from, 0));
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

    /// If `at` can't reach a function that was reached before it, then `at` and
    /// everything above it on the stack are one round.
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
        round.sort_unstable_by_key(|member| member.index());
        self.components.push(round);
    }
}

/// The functions that each function calls.
fn calls(program: &Program) -> Vec<Vec<FnId>> {
    // The calls are in the same order as `walk::within` visits them. That
    // function allocates for each body with matches. This reuses one stack.
    let mut pending = Vec::new();
    program
        .functions()
        .iter()
        .map(|function| {
            let mut calls = Vec::new();
            if let Some(body) = function.body() {
                pending.push(program.expressions(body));
            }
            while let Some(mut rest) = pending.pop() {
                while let Some(id) = rest.next() {
                    match program.expr(id) {
                        Expr::Call(called, _) => calls.push(called),
                        Expr::Match(_, arms) => {
                            pending.push(rest);
                            for arm in program.arms(arms).iter().rev() {
                                pending.push(program.expressions(arm.body));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn breakers_only_remove_members_of_remaining_cycles() {
        let [first, helper, second, direct, left, right] = [0, 1, 2, 3, 4, 5].map(FnId::at);
        let calls = vec![
            vec![second],
            vec![direct],
            vec![first, left],
            vec![direct, helper],
            vec![right],
            vec![left, first, helper],
        ];
        let graph = Graph {
            rounds: rounds(&calls),
            calls,
        };
        assert_eq!(breakers(&graph), [true, false, false, true, true, false]);
    }

    #[test]
    fn finds_what_the_entry_reaches_and_what_runs_once() {
        let [entry, setup, helper, walk, step] = [0, 1, 2, 3, 4].map(FnId::at);
        let graph = Graph {
            calls: vec![
                vec![setup, walk, helper], // entry
                vec![helper],              // setup
                vec![],                    // helper, which is called twice
                vec![step, walk],          // walk, which is a loop
                vec![],                    // step, which the loop calls
                vec![setup],               // a function that nothing calls
            ],
            rounds: Vec::new(),
        };
        let functions = |which: Vec<bool>| -> Vec<_> {
            (which.iter().enumerate())
                .filter(|&(_, &is)| is)
                .map(|(at, _)| FnId::at(at))
                .collect()
        };
        assert_eq!(
            functions(graph.reached(entry)),
            [entry, setup, helper, walk, step]
        );
        assert_eq!(functions(graph.run_once(entry)), [entry, setup]);
    }
}
