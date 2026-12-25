//! Resolves method calls and field reads once the receiver's type is known.
//!
//! In `|x| x.size() + 1`, the type of `x` is unknown when `x.size()` is checked,
//! so the call becomes a [`PendingMethod`]. [`Checker::settle_methods`] goes over
//! the pending ones until no more can be resolved. Resolving one gives types to
//! its arguments and its result, which can decide the receiver of another.
//!
//! [`candidates`] finds the members that a call can mean, and [`structural`]
//! handles tuples, records and tag rows. The other modules build the errors.

use crate::check::pending::{Pass, apply_signature};
use crate::check::unify::{Scheme, free_variables};
use crate::check::{
    BoundMember, BoundSite, Checker, MethodImpl, MethodSource, PendingMethod, Reach, Ty, View,
};
use crate::diagnostic::PassError;
use rustc_hash::FxHashSet as HashSet;

mod candidates;
mod generic;
mod lacking;
mod members;
mod misfit;
mod numeral_receivers;
mod ordering;
mod origin;
mod structural;

use numeral_receivers::NumeralReceivers;
use structural::Structural;

/// The result of trying to resolve one pending method.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Attempt {
    Resolved,
    /// Its receiver or its arguments do not decide the method yet.
    Waits,
}

impl Checker<'_> {
    /// Resolves the pending methods from `start` on. A method call on a type
    /// variable in `generic` stays pending. The variable is one that the
    /// definition will be generic in, or part of a top-level value's type that
    /// later uses decide.
    ///
    /// The final pass returns an error for any other method that is still
    /// pending.
    pub(in crate::check) fn settle_methods(
        &mut self,
        start: usize,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        let mut generic = generic.clone();
        let mut unresolved: Vec<_> = (start..self.work.pending_methods.len())
            .filter(|index| !self.work.pending_methods[*index].resolved)
            .collect();
        loop {
            if pass != Pass::Waiting && self.may_spread(&unresolved, &generic) {
                self.spread_generic(start, &mut generic);
            }
            let tried = unresolved.len();
            let added = self.work.pending_methods.len();
            let mut waiting = Vec::new();
            let mut numerals = NumeralReceivers::default();
            for index in unresolved {
                match self.settle_method(index, pass, &generic, &mut numerals)? {
                    Attempt::Resolved => {
                        self.work.pending_methods[index].resolved = true;
                        numerals.forget();
                    }
                    Attempt::Waits => waiting.push(index),
                }
            }
            let has_progress = waiting.len() < tried;
            waiting.extend(added..self.work.pending_methods.len());
            if waiting.is_empty() {
                return Ok(());
            }
            if !has_progress
                && (pass != Pass::Final || !self.default_consumed(&waiting, &generic)?)
            {
                return Ok(());
            }
            unresolved = waiting;
        }
    }

    fn settle_method(
        &mut self,
        index: usize,
        pass: Pass,
        generic: &HashSet<u32>,
        numerals: &mut NumeralReceivers,
    ) -> Result<Attempt, PassError> {
        let pending = self.work.pending_methods[index].clone();
        match self.field_candidates(&pending).as_slice() {
            [] => {}
            [field] => {
                self.apply_field(&pending, field)?;
                return Ok(Attempt::Resolved);
            }
            _ => return Ok(Attempt::Waits),
        }
        match self.structural(&pending, pass)? {
            Structural::Resolved => return Ok(Attempt::Resolved),
            Structural::Waits => return Ok(Attempt::Waits),
            Structural::OtherReceiver => {}
        }
        let variable = match self.env.infer.resolve(pending.receiver).view() {
            View::Var(variable) => Some(variable),
            _ => None,
        };
        // A method on a generic receiver stays pending, and can become a bound of
        // the definition.
        let is_generic = variable.is_some_and(|variable| generic.contains(&variable));
        let candidates = if is_generic || (variable.is_some() && pass == Pass::Waiting) {
            Vec::new()
        } else {
            let may_misfit = pass == Pass::Final || variable.is_none();
            self.method_candidates(&pending, may_misfit, numerals)
        };
        match candidates.as_slice() {
            [] if variable.is_some() => self.settle_unknown(&pending, pass),
            [] => self.settle_missing(&pending, pass),
            [candidate] => {
                if let Some(error) = self.no_numeral(&pending) {
                    return Err(error);
                }
                self.work.resolving_requirement = Some(index);
                let applied = self.apply_method(&pending, candidate);
                self.work.resolving_requirement = None;
                applied?;
                Ok(Attempt::Resolved)
            }
            _ => Ok(Attempt::Waits),
        }
    }

    /// Settles a member of a receiver whose type is unknown. In the final pass,
    /// a field read means a field of the type whose block it is written in. If
    /// that type has no such field, the receiver becomes a record.
    fn settle_unknown(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Attempt, PassError> {
        let is_read = pending.reach == Reach::Bare && pending.arguments.is_empty();
        if !is_read || pass != Pass::Final {
            return Ok(Attempt::Waits);
        }
        let field = self
            .block_field(pending)
            .unwrap_or_else(|| Self::projection(pending.name));
        self.apply_field(pending, &field)?;
        Ok(Attempt::Resolved)
    }

    /// Settles a member that the receiver's type does not have. The error waits
    /// for the final pass, when the result type can be part of a suggested
    /// bound.
    fn settle_missing(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Attempt, PassError> {
        if pass != Pass::Final {
            return Ok(Attempt::Waits);
        }
        if pending.reach != Reach::Bare && self.postpone(pending) {
            return Ok(Attempt::Resolved);
        }
        // A field that exists but has another type gives a type mismatch.
        if let Some(field) = self.declared_field(pending) {
            self.apply_field(pending, &field)?;
            return Ok(Attempt::Resolved);
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        Err(match receiver.view() {
            View::Rigid(_) => self.unbounded(pending),
            _ if let Some(error) = self.unordered(pending, &receiver) => error,
            _ => self.lacking(pending, &receiver),
        })
    }

    /// Gives the type `[]` to the first receiver of `waiting` that nothing can
    /// decide, or returns an error for it. Returns whether there was one.
    fn default_consumed(
        &mut self,
        waiting: &[usize],
        generic: &HashSet<u32>,
    ) -> Result<bool, PassError> {
        let is_generic = |index: usize| {
            let receiver = self.work.pending_methods[index].receiver;
            matches!(self.env.infer.resolve(receiver).view(),
                View::Var(variable) if generic.contains(&variable))
        };
        let Some(&index) = waiting.iter().find(|&&index| !is_generic(index)) else {
            return Ok(false);
        };
        let pending = self.work.pending_methods[index].clone();
        if !self.is_only_consumed(pending.receiver, waiting) {
            return Err(self.undecided(&pending));
        }
        let empty = Ty::variants(Vec::new(), None);
        self.unify_at(pending.module, pending.span, &pending.receiver, &empty)?;
        Ok(true)
    }

    /// Whether the program only compares or shows values of the receiver's type.
    /// In `[] == []`, this is true of the type of the elements. No element exists,
    /// so that type can be the tag row without tags, which has no values.
    fn is_only_consumed(&self, receiver: Ty, waiting: &[usize]) -> bool {
        let receiver = self.env.infer.resolve(receiver);
        if !matches!(receiver.view(), View::Var(_)) {
            return false;
        }
        let consumers = [self.prelude.equals, self.prelude.inspect];
        waiting
            .iter()
            .map(|&index| &self.work.pending_methods[index])
            .filter(|pending| self.env.infer.resolve(pending.receiver) == receiver)
            .all(|pending| pending.numeral.is_none() && consumers.contains(&Some(pending.name)))
    }

    /// Whether [`Self::spread_generic`] can change how a pending method is
    /// resolved. It scans every pending method, so it is worth skipping.
    fn may_spread(&self, unresolved: &[usize], generic: &HashSet<u32>) -> bool {
        !generic.is_empty()
            && unresolved.iter().any(|&index| {
                matches!(
                    self.env.infer.resolve(self.work.pending_methods[index].receiver).view(),
                    View::Var(variable) if !generic.contains(&variable)
                )
            })
    }

    /// Adds the type variables that a method on a generic receiver has in its
    /// arguments and result.
    pub(in crate::check) fn spread_generic(&self, start: usize, generic: &mut HashSet<u32>) {
        loop {
            let before = generic.len();
            let bound: Vec<u32> = generic
                .iter()
                .flat_map(|&variable| free_variables(self.env.infer.resolve(Ty::var(variable))))
                .collect();
            generic.extend(bound);
            for pending in &self.work.pending_methods[start..] {
                let receiver = free_variables(self.env.infer.resolve(pending.receiver));
                if receiver.iter().any(|variable| generic.contains(variable)) {
                    generic.extend(receiver);
                    for ty in pending.arguments.iter().chain([&pending.result]) {
                        generic.extend(free_variables(self.env.infer.resolve(ty)));
                    }
                }
            }
            if generic.len() == before {
                return;
            }
        }
    }

    fn apply_field(&mut self, pending: &PendingMethod, scheme: &Scheme) -> Result<(), PassError> {
        if let Some(error) = self.sealed_read(pending) {
            return Err(error);
        }
        apply_signature(&mut self.env.infer, pending, scheme, &self.names)
            .map_err(|misfit| self.misfit(pending, misfit, None))?;
        self.merge_read(pending)?;
        if let Some(site) = pending.site {
            self.work.checked.projections.insert(site, pending.name);
        }
        Ok(())
    }

    fn apply_method(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> Result<(), PassError> {
        if let Some(error) = self.lambda_too_early(pending, implementation) {
            return Err(error);
        }
        let replacements = apply_signature(
            &mut self.env.infer,
            pending,
            &implementation.scheme,
            &self.names,
        )
        .map_err(|misfit| self.misfit(pending, misfit, Some(implementation.target)))?;
        // Specialization chooses the implementation of a bound.
        if implementation.source == MethodSource::Bound {
            if let Some(site) = pending.site {
                self.work.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner: pending.receiver,
                        member: pending.name,
                    },
                });
            }
        } else {
            if let Some(site) = pending.site {
                self.work
                    .checked
                    .methods
                    .insert(site, implementation.target);
            }
            self.oblige(
                pending.module,
                pending.span,
                implementation.target,
                &replacements,
            )?;
        }
        Ok(())
    }
}
