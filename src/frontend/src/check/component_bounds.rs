//! Divide a component's inferred bounds among its definitions.
//!
//! Definitions that may call each other by a member's spelling are inferred
//! together, but a definition needs only the bounds of what it does use. A
//! bound of an unrelated definition would name types that no use determines.

use rustc_hash::FxHashMap as HashMap;

use super::{Bound, ModuleSite};
use crate::Symbol;
use crate::declarations as n;

pub(super) struct RequiredBound {
    pub(super) bound: Bound,
    /// The uses that require the bound.
    pub(super) sites: Vec<ModuleSite>,
}

/// A use of a definition whose own bounds are still being inferred.
pub(super) struct ComponentUse {
    pub(super) site: ModuleSite,
    pub(super) definition: Symbol,
}

pub(super) fn divide(
    functions: &[&n::Function],
    uses: &[ComponentUse],
    bounds: &[RequiredBound],
) -> HashMap<Symbol, Vec<Bound>> {
    let index: HashMap<_, _> = functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name, index))
        .collect();
    let mut called = vec![Vec::new(); functions.len()];
    for ComponentUse { site, definition } in uses {
        for user in containing(functions, *site) {
            called[user].push(index[definition]);
        }
    }
    let required_by: Vec<Vec<usize>> = bounds
        .iter()
        .map(|required| {
            let sites = required.sites.iter();
            sites
                .flat_map(|site| containing(functions, *site))
                .collect()
        })
        .collect();
    functions
        .iter()
        .enumerate()
        .map(|(start, function)| {
            let reached = reached(start, &called);
            let needed = bounds
                .iter()
                .zip(&required_by)
                .filter(|(_, users)| users.iter().any(|&user| reached[user]))
                .map(|(required, _)| required.bound)
                .collect();
            (function.name, needed)
        })
        .collect()
}

/// A derived definition shares its span with the one it comes from.
fn containing(functions: &[&n::Function], site: ModuleSite) -> impl Iterator<Item = usize> {
    functions
        .iter()
        .enumerate()
        .filter(move |(_, function)| {
            function.module == site.module
                && function.clauses.iter().any(|clause| {
                    clause.span.start <= site.span.start && site.span.end <= clause.span.end
                })
        })
        .map(|(index, _)| index)
}

fn reached(start: usize, called: &[Vec<usize>]) -> Vec<bool> {
    let mut reached = vec![false; called.len()];
    let mut waiting = vec![start];
    while let Some(index) = waiting.pop() {
        if !std::mem::replace(&mut reached[index], true) {
            waiting.extend(&called[index]);
        }
    }
    reached
}
