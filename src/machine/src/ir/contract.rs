//! The rules between a function and its callers.
//!
//! Each function has a [`Contract`], and each parameter a [`Passing`]. Lowering
//! sets the effects and the frequency when it declares a function. Passing is
//! unset until claims are placed. Then the whole-program analysis in
//! `ownership` decides it once for every parameter.
//!
//! Later passes only remove work, so contracts stay true. Validation checks
//! each function against its own contract, without repeating the analysis.

use super::{Function, Program, Returns};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contract {
    pub effects: Effects,
    pub frequency: Frequency,
    /// A result can share the buffer of a parameter. Used for bounded text
    /// readers.
    pub(crate) returns_piece: bool,
    /// The function returns the digits of a natural followed by a text.
    pub(super) prepends_decimal: bool,
    pub(super) bounded_copy: bool,
}

/// The effects of a call besides computing its results.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Effects {
    /// None. A call can be removed if nothing reads its results.
    Inert,
    /// None, but the call might not return. It can't be removed, because a pass
    /// may have replaced its results with ranges that hold only after it
    /// returns.
    MayHang,
    /// The call can affect the outside world or release a claim, so it can't be
    /// removed.
    #[default]
    Observable,
}

/// How often a function is expected to run. Callers use this to lay out their
/// code.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Frequency {
    #[default]
    Ordinary,
    /// Rarely, such as the slow path of an operation on naturals.
    Rare,
}

/// Whether a call passes the claim on an argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Passing {
    /// The caller keeps its claim. The function doesn't release the value, and
    /// claims it before keeping it.
    Borrowed,
    /// The caller passes a claim. The function must release or keep it on every
    /// path.
    Owned,
}

/// Returns `source` with the passing of each parameter set.
///
/// A function that owns a parameter can't be inert: it must release the claim
/// even if nothing reads its results.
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

/// Returns whether each parameter is owned, by function and position.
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
