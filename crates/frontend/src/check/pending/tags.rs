use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, HashSet, Marks, ModuleSite, Pass, PassError,
    PendingTag, Reach, Reading, Symbol, TagPosition, TagResolution, Ty, TypePair, View, defect,
    show_pair,
};
use crate::ast::Arrow;

use crate::check::cause::{Cause, Field};
use crate::check::component_bounds::RequiredBound;
use crate::check::{UNDECLARED_CONSTRUCTOR, miscounted_fields};

impl Checker<'_> {
    /// Turn unresolved members on generic variables into bounds. Repeated uses
    /// of a member on one variable share a type.
    pub(in crate::check) fn inferred_bounds(
        &mut self,
        marks: Marks,
    ) -> Result<Vec<RequiredBound>, PassError> {
        let mut bounds: Vec<RequiredBound> = Vec::new();
        let held = self.held_variables(marks.methods);
        for index in marks.methods..self.work.pending_methods.len() {
            let pending = self.work.pending_methods[index].clone();
            // A member waiting on a top-level value's type is no bound: the
            // program's uses of the value decide it.
            if pending.resolved
                || self.is_held(pending.receiver, &held)
                || self.is_held(pending.result, &held)
            {
                continue;
            }
            let owner = self.env.infer.resolve(pending.receiver);
            let mut parameters = pending.arguments.clone();
            if pending.reach != Reach::Type {
                parameters.insert(0, owner);
            }
            let arrow = Arrow::of_name(self.symbols.text(pending.name));
            let ty = Ty::function(parameters, arrow, pending.result);
            let member = pending.name;
            let site = ModuleSite {
                module: pending.module,
                span: pending.span,
            };
            let shares = |bound: &Bound| {
                bound.member == member
                    && bound.reach == pending.reach
                    && self.env.infer.resolve(bound.owner) == owner
            };
            // A field read keeps the module that wrote it, which decides
            // whether a sealed type's field meets the bound.
            let reader = pending.origin.unwrap_or(site).module;
            let same_reader = |bound: &Bound| {
                pending.reach != Reach::Bare
                    || bound.origin.is_some_and(|origin| origin.module == reader)
            };
            let found = bounds
                .iter()
                .position(|RequiredBound { bound, .. }| shares(bound) && same_reader(bound));
            let read_elsewhere = bounds
                .iter()
                .find(|RequiredBound { bound, .. }| shares(bound))
                .map(|RequiredBound { bound, .. }| bound.ty);
            if let (None, Some(existing)) = (found, read_elsewhere) {
                self.unify_at(pending.module, pending.span, &ty, &existing)?;
            }
            match found {
                Some(at) => {
                    let RequiredBound { bound, sites } = &mut bounds[at];
                    sites.push(site);
                    bound.numeral = bound.numeral.or(pending.numeral);
                    let existing = bound.ty;
                    self.unify_at(pending.module, pending.span, &ty, &existing)?;
                }
                None => bounds.push(RequiredBound {
                    bound: Bound {
                        owner,
                        member,
                        ty,
                        reach: pending.reach,
                        through: None,
                        numeral: pending.numeral,
                        origin: pending.origin.or(Some(site)),
                    },
                    sites: vec![site],
                }),
            }
            if let Some(site) = pending.site {
                self.work.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner,
                        member: pending.name,
                    },
                });
            }
            self.work.pending_methods[index].resolved = true;
        }
        Ok(bounds)
    }

    /// Iterate methods, ambiguous constructors, and joins together because each
    /// can constrain the others.
    pub(in crate::check) fn settle(&mut self, marks: Marks) -> Result<(), PassError> {
        self.settle_by(marks, Pass::Waiting, &HashSet::default())
    }

    pub(in crate::check) fn settle_by(
        &mut self,
        marks: Marks,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        // An update waits for its copied value's type only while waiting
        // is all that happens. Before anything is chosen, what is known
        // is settled, and an update still waiting copies a record.
        if pass != Pass::Waiting
            && self.work.pending_updates[marks.updates..]
                .iter()
                .any(|pending| !pending.resolved)
        {
            self.settle_by(marks, Pass::Waiting, generic)?;
            self.settle_updates(marks.updates, true)?;
        }
        loop {
            self.settle_methods(marks.methods, pass, generic)?;
            let updates = self.settle_updates(marks.updates, false)?;
            let tags = self.settle_tags(marks.tags)?;
            let joins_changed =
                self.resolve_join_inputs(marks, crate::check::joins::JoinResolution::Known)?;
            if !updates && !tags && !joins_changed {
                return Ok(());
            }
        }
    }

    /// An expected row selects the structural tag; other expected types select
    /// a declared constructor.
    pub(in crate::check) fn settle_tags(&mut self, start: usize) -> Result<bool, PassError> {
        let mut progress = self.settle_bare(TagResolution::Wait)?;
        for index in start..self.work.pending_tags.len() {
            if self.work.pending_tags[index].resolved {
                continue;
            }
            let pending = self.work.pending_tags[index].clone();
            match self.env.infer.resolve(pending.result).view() {
                View::Var(_) => continue,
                View::Variants(tags, _) => {
                    if pending.position == TagPosition::Pattern
                        && let Some(reason) =
                            self.impossible_tag(pending.dual.spelling, pending.result)
                    {
                        let ty = pending.result;
                        return Err(self.mismatch(pending.module, pending.span, &ty, &ty, &reason));
                    }
                    let fields = pending.fields.clone().unwrap_or_default();
                    let fields = match tags
                        .iter()
                        .find(|(label, _)| *label == pending.dual.spelling)
                    {
                        Some((_, expected_type)) if expected_type.len() == fields.len() => {
                            for (at, (field, expected_type)) in
                                fields.iter().zip(expected_type.iter()).enumerate()
                            {
                                self.field_flows(&pending, at, field, expected_type)?;
                            }
                            expected_type.to_vec()
                        }
                        _ => fields,
                    };
                    let row = self.tag(pending.dual.spelling, fields);
                    self.unify_at(pending.module, pending.span, &row, &pending.result)
                        .map_err(|error| self.explain_recorded(error, pending.at(), None))?;
                    self.work
                        .checked
                        .readings
                        .insert(pending.dual.site, Reading::Tag(pending.dual.spelling));
                }
                _ => self.settle_nominal(&pending)?,
            }
            self.work.pending_tags[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    /// At function type, a bare tag takes fields from the parameters. Otherwise
    /// it has no fields, including when defaulting.
    pub(super) fn settle_bare(&mut self, resolution: TagResolution) -> Result<bool, PassError> {
        let count = self.work.pending_bare.len();
        let mut waiting = 0;
        for index in 0..count {
            let pending = self.work.pending_bare[index];
            let expected_type = match self.env.infer.resolve(pending.ty).view() {
                View::Var(_) if resolution == TagResolution::Wait => {
                    self.work.pending_bare[waiting] = pending;
                    waiting += 1;
                    continue;
                }
                View::Function(parameters, _) => {
                    let row = self.tag(pending.label, parameters.to_vec());
                    Ty::function(parameters.to_vec(), Arrow::Pure, row)
                }
                _ => self.tag(pending.label, Vec::new()),
            };
            let at = ModuleSite {
                module: pending.module,
                span: pending.span,
            };
            self.unify_at(pending.module, pending.span, &expected_type, &pending.ty)
                .map_err(|error| self.explain_recorded(error, at, None))?;
        }
        self.work.pending_bare.truncate(waiting);
        Ok(waiting != count)
    }

    /// Choose the sole constructor candidate or the one matching the expected
    /// type.
    pub(in crate::check) fn settle_nominal(
        &mut self,
        pending: &PendingTag,
    ) -> Result<(), PassError> {
        let head = match self.env.infer.resolve(pending.result).view() {
            View::Named(head, _) => Some(head),
            View::Function(_, result) => match result.view() {
                View::Named(head, _) => Some(head),
                _ => None,
            },
            _ => None,
        };
        if let Some(head) = head
            && let Some(unimported) =
                self.unimported_constructor(pending.module, head, pending.dual.spelling)
        {
            // The word alone is another type's constructor here.
            let message = format!(
                "constructor `{}.{}` is not imported",
                self.symbols.spelling(head),
                self.symbols.text(pending.dual.spelling)
            );
            return Err(unimported.advise(PassError::at(pending.module, pending.span, message)));
        }
        let chosen = match pending.dual.candidates.as_slice() {
            [only] => *only,
            candidates => {
                let Some(head) = head else {
                    return Err(self.ambiguous(pending));
                };
                *candidates
                    .iter()
                    .find(|candidate| self.constructor_owner(**candidate) == Some(head))
                    .ok_or_else(|| {
                        PassError::at(
                            pending.module,
                            pending.span,
                            format!(
                                "type `{}` has no constructor `{}`",
                                self.symbols.spelling(head),
                                self.symbols.text(pending.dual.spelling)
                            ),
                        )
                    })?
            }
        };
        if let Some(home) = pending.dual.home
            && home != chosen
        {
            let owner = self
                .constructor_owner(home)
                .map_or("", |owner| self.symbols.spelling(owner));
            let other = self
                .constructor_owner(chosen)
                .map_or("", |owner| self.symbols.spelling(owner));
            let word = self.symbols.text(pending.dual.spelling);
            let message = format!("`{word}` is `{owner}.{word}` here, not `{other}.{word}`");
            return Err(PassError::at(pending.module, pending.span, message)
                .note(format!(
                    "inside the block of `{owner}`, its own constructors need no type name"
                ))
                .help(format!("name the other type: `{other}.{word}`")));
        }
        let scheme = self
            .env
            .constructors
            .get(&chosen)
            .cloned()
            .ok_or_else(|| defect(UNDECLARED_CONSTRUCTOR).at(pending.at()))?;
        let ty = self.env.infer.instantiate(&scheme);
        // Report the type the constructor builds when the expected type
        // differs.
        let builds = |checker: &mut Self, built: &Ty| {
            let expected_type = checker.env.infer.resolve(pending.result);
            checker.env.infer.unify(pending.result, built).map_err(|_| {
                let TypePair { expected, found } = show_pair(
                    expected_type,
                    checker.env.infer.resolve(built),
                    &checker.names,
                );
                let error = PassError::at(pending.module, pending.span, "mismatched types")
                    .expected_found(expected, found.clone())
                    .note(format!(
                        "`{}` builds `{found}`",
                        checker.symbols.text(pending.dual.spelling)
                    ));
                checker.explain_recorded(error, pending.at(), None)
            })
        };
        match &pending.fields {
            None => builds(self, &ty)?,
            Some(fields) => {
                let (parameters, result) = match ty.view() {
                    View::Function(parameters, result) => (parameters, result),
                    _ => (&[][..], ty),
                };
                if parameters.len() != fields.len() {
                    let name = self.symbols.text(pending.dual.spelling);
                    return Err(miscounted_fields(
                        name,
                        parameters.len(),
                        fields.len(),
                        pending.position,
                    )
                    .at(pending.module, pending.span));
                }
                builds(self, &result)?;
                for (at, (field, parameter)) in fields.iter().zip(parameters.iter()).enumerate() {
                    if let Some(written) = pending.field_sites.get(at)
                        && !parameter.has_variables()
                    {
                        let cause = Cause::Field(Field {
                            constructor: chosen,
                            at,
                            ty: *parameter,
                        });
                        let site = ModuleSite {
                            module: pending.module,
                            span: written.span,
                        };
                        self.work.causes.insert(site, cause);
                    }
                    self.field_flows(pending, at, field, parameter)?;
                }
            }
        }
        self.work
            .checked
            .readings
            .insert(pending.dual.site, Reading::Constructor(chosen));
        Ok(())
    }

    pub(in crate::check) fn constructor_owner(&self, constructor: Symbol) -> Option<Symbol> {
        let scheme = self.env.constructors.get(&constructor)?;
        let result = match scheme.ty.view() {
            View::Function(_, result) => result,
            _ => scheme.ty,
        };
        match result.view() {
            View::Named(owner, _) => Some(owner),
            _ => None,
        }
    }

    /// Report ambiguity only when several types claim the name and the expected
    /// type cannot distinguish them.
    pub(in crate::check) fn ambiguous(&self, pending: &PendingTag) -> PassError {
        let word = self.symbols.text(pending.dual.spelling);
        let readings: Vec<_> = pending
            .dual
            .candidates
            .iter()
            .filter_map(|candidate| self.constructor_owner(*candidate))
            .map(|owner| format!("`{}.{word}`", self.symbols.spelling(owner)))
            .collect();
        let message = format!("constructor `{word}` is ambiguous here");
        PassError::at(pending.module, pending.span, message)
            .note("more than one type has it")
            .help(format!("name the type: {}", readings.join(" or ")))
    }
}
