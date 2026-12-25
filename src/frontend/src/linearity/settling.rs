//! Finds the contract of every function's parameters, where calls may be
//! recursive.

use super::{Contract, Facts};

type Contracts = Vec<Vec<Contract>>;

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

/// Returns the contract of every parameter. None of them is unknown.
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

/// Finds contracts in rounds until one changes nothing. Each round is joined
/// with the contracts before it. That moves a contract in one direction through
/// a finite lattice, so the rounds end.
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

/// Settles at least one of the contracts that more rounds wouldn't make known.
///
/// If a cycle of calls only passes a resource on, nothing in it takes the
/// resource, so each function in it lends it. A function that waits for such a
/// cycle may still take the resource, as `close_after!` does after its callback
/// returns. Its contract is left unknown.
fn settle_cycles(facts: &Facts<'_>, contracts: &mut Contracts, unknown: &[ParameterAt]) {
    let mut assumed = contracts.clone();
    for at in unknown {
        at.set(&mut assumed, Contract::Lent);
    }
    let learned = facts.contracts(&assumed);
    // Every callee has a contract here. If a parameter's contract is still
    // unknown, no path returns with the resource.
    let (unreturned, waiting): (Vec<ParameterAt>, Vec<_>) = unknown
        .iter()
        .partition(|at| at.of(&learned) == Contract::Unknown);
    let lent = lent_together(facts, assumed, &learned, waiting);
    for at in unreturned.iter().chain(&lent) {
        at.set(contracts, Contract::Lent);
    }
    if unreturned.is_empty() && lent.is_empty() {
        // Each of these waits for another that takes the resource if the rest
        // lend it. Use the contracts that this assumption gives.
        for at in unknown {
            let contract = at.of(&learned);
            if contract != Contract::Lent {
                at.set(contracts, contract);
            }
        }
    }
}

/// Returns the parameters in `waiting` that lend when only they are assumed to.
/// `learned` has the contracts that follow when all of `waiting` are assumed to
/// lend, as in `assumed`.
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
