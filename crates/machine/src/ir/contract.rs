//! What a function promises its callers and requires of them.
//!
//! Each function carries one [`Contract`], and each of its parameters a
//! [`Passing`]. Lowering states effects and frequency as it declares a
//! function. How each parameter's claim passes is decided once, where claims
//! are placed, by the whole-program fixed point in `ownership`; before that
//! no parameter has one. Passes after that point only remove work, which
//! keeps every promise true. Validation checks each function against its own
//! contract, never by a fixed point.

use super::{Function, Program, Returns};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contract {
    pub effects: Effects,
    pub frequency: Frequency,
    /// A result may share a parameter's buffer. Used by bounded text readers.
    pub(crate) returns_piece: bool,
    pub(super) numeric: NumericRole,
    pub(super) bounded_copy: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum NumericRole {
    #[default]
    Other,
    PrependDecimal,
    SignedAdd,
}

impl Program {
    /// Whether a function's parameters may change: one with a body that no
    /// later tier finds by the order of its parameters, other than the entry.
    pub(super) fn is_reshapable(&self, id: super::FunctionId) -> bool {
        let contract = &self.function(id).contract;
        id != self.entry()
            && *contract
                == Contract {
                    effects: contract.effects,
                    frequency: contract.frequency,
                    ..Contract::default()
                }
    }
}

impl Contract {
    pub(super) fn prepends_decimal(&self) -> bool {
        self.numeric == NumericRole::PrependDecimal
    }
}

/// What a call does besides compute its results.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Effects {
    /// Nothing a caller can see, and it is seen to end: a call whose results
    /// nothing reads may be removed.
    Inert,
    /// Nothing a caller can see, but it is not seen to end, so every call
    /// stays.
    Unending,
    /// It may act on the world or give up a claim, so every call stays.
    #[default]
    Observable,
}

/// How often a function is expected to run, for the layout of its callers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Frequency {
    #[default]
    Ordinary,
    /// Only on paths a program rarely takes, such as a slow case of a
    /// natural's arithmetic.
    Rare,
}

/// How a parameter's reference count passes at a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Passing {
    /// The caller keeps its claim, and the function neither gives up the
    /// value nor keeps it without claiming it.
    Borrowed,
    /// The caller passes a claim, which the function gives up or keeps on
    /// every path.
    Owned,
}

/// `source` with each parameter's passing decided. A call nothing reads
/// that would be given a claim still gives it up, so a function owning a
/// parameter is no longer inert.
pub(super) fn decide_passing(source: &Program, owned: &[Vec<bool>]) -> Program {
    let mut decided = source.clone();
    for (function, owned) in decided.functions.iter_mut().zip(owned) {
        for (parameter, &owned) in decided.parameters[function.parameters.range()]
            .iter_mut()
            .zip(owned)
        {
            parameter.passing = Some(if owned {
                Passing::Owned
            } else {
                Passing::Borrowed
            });
        }
        if owned.contains(&true) {
            function.contract.effects = Effects::Observable;
        }
    }
    decided
}

/// Whether each parameter is owned, by function and position, as
/// [`decide_passing`] stored it.
///
/// # Panics
/// If passing has not been decided for a function.
pub(super) fn owned_parameters(program: &Program) -> Vec<Vec<bool>> {
    program
        .functions()
        .iter()
        .map(|function| {
            program.parameters[function.parameters.range()]
                .iter()
                .map(|parameter| {
                    parameter
                        .passing
                        .expect("passing is decided where claims are placed")
                        == Passing::Owned
                })
                .collect()
        })
        .collect()
}

/// Whether `function` keeps the rules its contract states.
pub(super) fn check(program: &Program, function: &Function) -> Result<(), String> {
    let passing: Vec<_> = program.parameters[function.parameters.range()]
        .iter()
        .map(|parameter| parameter.passing)
        .collect();
    if passing.iter().any(Option::is_some) && passing.iter().any(Option::is_none) {
        return Err("has passing decided for some parameters and not others".into());
    }
    if function.contract.effects != Effects::Inert {
        return Ok(());
    }
    if function.returns == Returns::Never {
        return Err("is inert but never returns, so its calls have no results to read".into());
    }
    if passing.contains(&Some(Passing::Owned)) {
        return Err("is inert but owns a parameter, whose claim a call gives up".into());
    }
    Ok(())
}
