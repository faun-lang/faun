use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, HashSet, Marks, ModuleId, ModuleSite, Pass,
    PassError, PendingTag, Reach, Symbol, TagResolution, Ty, TypePair, View, defect, show,
    show_pair,
};
use crate::ast::Arrow;
use crate::hir as h;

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
            let found = bounds
                .iter()
                .position(|RequiredBound { bound, .. }| shares(bound));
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

    /// A word a declaration owns is a constructor, of the type its
    /// position expects once that is known.
    pub(in crate::check) fn settle_tags(&mut self, start: usize) -> Result<bool, PassError> {
        let mut progress = self.settle_bare(TagResolution::Wait)?;
        for index in start..self.work.pending_tags.len() {
            if self.work.pending_tags[index].resolved {
                continue;
            }
            let pending = self.work.pending_tags[index].clone();
            if matches!(self.env.infer.resolve(pending.result).view(), View::Var(_)) {
                continue;
            }
            self.settle_nominal(&pending)?;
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
        if let View::Variants(..) = self.env.infer.resolve(pending.result).view() {
            return Err(self.owned_in_row(pending));
        }
        let chosen = match (pending.dual.home, pending.dual.candidates.as_slice()) {
            (None, [only]) => *only,
            (home, candidates) => {
                let Some(head) = head else {
                    return home
                        .ok_or_else(|| self.undecided_word(pending))
                        .and_then(|home| {
                            self.settle_nominal(&PendingTag {
                                dual: h::Dual {
                                    candidates: vec![home],
                                    home: None,
                                    ..pending.dual.clone()
                                },
                                ..pending.clone()
                            })
                        });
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
        self.work.checked.chosen.insert(pending.dual.site, chosen);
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

    /// The constructors a word names here, as `Type.Word`.
    fn readings(&self, pending: &PendingTag) -> Vec<String> {
        let word = self.symbols.text(pending.dual.spelling);
        pending
            .dual
            .home
            .as_ref()
            .map_or(pending.dual.candidates.as_slice(), std::slice::from_ref)
            .iter()
            .filter_map(|candidate| self.constructor_owner(*candidate))
            .map(|owner| format!("`{}.{word}`", self.symbols.spelling(owner)))
            .collect()
    }

    /// A word several types own, which nothing in its definition chose
    /// between.
    pub(in crate::check) fn undecided_word(&self, pending: &PendingTag) -> PassError {
        let word = self.symbols.text(pending.dual.spelling);
        let readings = self.readings(pending).join(" or ");
        PassError::at(
            pending.module,
            pending.span,
            format!("`{word}` could be {readings}"),
        )
        .label("nothing in this definition decides which")
        .note(format!(
            "more than one type here has a constructor `{word}`"
        ))
        .help(format!(
            "write {readings}, or give the definition a signature that names the type"
        ))
    }

    /// A word a type owns, written where a row is expected.
    fn owned_in_row(&self, pending: &PendingTag) -> PassError {
        let word = self.symbols.text(pending.dual.spelling);
        let readings = self.readings(pending).join(" or ");
        let expected = show(self.env.infer.resolve(pending.result), &self.names);
        let owners: Vec<_> = pending
            .dual
            .candidates
            .iter()
            .filter_map(|candidate| self.constructor_owner(*candidate))
            .collect();
        PassError::at(
            pending.module,
            pending.span,
            format!("`{word}` is {readings} throughout this module, never a tag"),
        )
        .label(format!("a `{expected}` is expected here"))
        .note(OWNED_WORDS_NOTE)
        .help(self.owned_word_help(pending.module, pending.dual.spelling, &owners))
    }

    /// How a module that owns `word` through `owners` can write it as a tag.
    pub(in crate::check) fn owned_word_help(
        &self,
        module: ModuleId,
        word: Symbol,
        owners: &[Symbol],
    ) -> String {
        let word = self.symbols.text(word);
        let prelude = [self.prelude.bool_, self.prelude.order, self.prelude.result];
        let declared = |owner: &Symbol| {
            self.declaration(*owner)
                .is_some_and(|data| data.module == module)
        };
        match owners {
            [owner] if prelude.contains(owner) => format!(
                "rename the tag: every module imports `{}.*`",
                self.symbols.spelling(*owner)
            ),
            [owner] if declared(owner) => {
                let owner = self.symbols.spelling(*owner);
                format!(
                    "rename the constructor, or, if `{owner}` has no methods, make it an alias of a row: `{owner} = [...]`"
                )
            }
            _ => {
                let owner = owners
                    .iter()
                    .find(|owner| !declared(owner))
                    .or_else(|| owners.first())
                    .map_or("", |owner| self.symbols.spelling(*owner));
                format!(
                    "rename the tag, or import `{owner}` without `.*` and write `{owner}.{word}` for the constructor"
                )
            }
        }
    }
}

/// Why a word cannot be a tag in a module that owns it.
pub(in crate::check) const OWNED_WORDS_NOTE: &str =
    "a module's own constructors, and those it imports with `.*`, own their words throughout it";
