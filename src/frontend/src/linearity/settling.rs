//! The contract of every function's parameters, over calls that may be recursive.

use super::{Contract, Facts};

type Contracts = Vec<Vec<Contract>>;

/// A parameter of the function at an index.
#[derive(Clone, Copy)]
struct ParameterAt {
    function: usize,
    parameter: usize,
}

impl ParameterAt {
    fn of(self, contracts: &Contracts) -> Contract {
        contracts[self.function][self.parameter]
    }

    fn set(self, contracts: &mut Contracts, contract: Contract) {
        contracts[self.function][self.parameter] = contract;
    }
}

/// Every contract, none of them unknown.
pub(super) fn settle(facts: &Facts<'_>) -> Contracts {
    let mut contracts = facts.given();
    loop {
        learn(facts, &mut contracts);
        let unknown = unknown(&contracts);
        if unknown.is_empty() {
            return contracts;
        }
        settle_cycles(facts, &mut contracts, &unknown);
    }
}

/// Join each round's information with the previous contracts. The finite
/// lattice guarantees a fixed point.
fn learn(facts: &Facts<'_>, contracts: &mut Contracts) {
    loop {
        let mut learned = facts.contracts(contracts);
        let known = contracts.iter().flatten();
        for (learned, known) in learned.iter_mut().flatten().zip(known) {
            *learned = known.and(*learned);
        }
        if learned == *contracts {
            return;
        }
        *contracts = learned;
    }
}

fn unknown(contracts: &Contracts) -> Vec<ParameterAt> {
    let mut unknown = Vec::new();
    for (function, parameters) in contracts.iter().enumerate() {
        for (parameter, contract) in parameters.iter().enumerate() {
            if *contract == Contract::Unknown {
                unknown.push(ParameterAt {
                    function,
                    parameter,
                });
            }
        }
    }
    unknown
}

/// Settle at least one of the contracts that no more rounds would make known.
///
/// A cycle of calls that only pass a resource on lends it, since nothing in it
/// takes the resource. A function that waits for such a cycle may still take
/// it, as `close_after!` does once its callback returns, and is left unknown.
fn settle_cycles(facts: &Facts<'_>, contracts: &mut Contracts, unknown: &[ParameterAt]) {
    let mut assumed = contracts.clone();
    for at in unknown {
        at.set(&mut assumed, Contract::Lent);
    }
    let learned = facts.contracts(&assumed);
    // With every callee known, no path returns with the resource.
    let (unreturned, waiting): (Vec<ParameterAt>, Vec<_>) = unknown
        .iter()
        .partition(|at| at.of(&learned) == Contract::Unknown);
    let lent = lent_together(facts, assumed, &learned, waiting);
    for at in unreturned.iter().chain(&lent) {
        at.set(contracts, Contract::Lent);
    }
    if unreturned.is_empty() && lent.is_empty() {
        // Each waits for one that takes the resource where the others lend it.
        for at in unknown {
            let contract = at.of(&learned);
            if contract != Contract::Lent {
                at.set(contracts, contract);
            }
        }
    }
}

/// Which of `waiting` lend, where only they are assumed to. `learned` is what
/// the walks show with all of them `assumed`.
fn lent_together(
    facts: &Facts<'_>,
    mut assumed: Contracts,
    learned: &Contracts,
    waiting: Vec<ParameterAt>,
) -> Vec<ParameterAt> {
    let (mut lent, mut withdrawn): (Vec<ParameterAt>, Vec<_>) = waiting
        .into_iter()
        .partition(|at| at.of(learned) == Contract::Lent);
    while !withdrawn.is_empty() {
        for at in withdrawn {
            at.set(&mut assumed, Contract::Unknown);
        }
        let learned = facts.contracts(&assumed);
        (lent, withdrawn) = lent
            .into_iter()
            .partition(|at| at.of(&learned) == Contract::Lent);
    }
    lent
}
