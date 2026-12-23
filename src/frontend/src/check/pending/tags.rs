use super::{
    Bound, BoundMember, BoundSite, Checker, HashSet, Marks, ModuleId, ModuleSite, Pass, PassError,
    Reach, Symbol, TagResolution, Ty, View,
};
use crate::ast::Arrow;

use crate::check::Finish;
use crate::check::component_bounds::RequiredBound;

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

    /// Iterate methods, updates, and joins together because each can
    /// constrain the others.
    pub(in crate::check) fn settle(&mut self, marks: Marks) -> Result<(), PassError> {
        let settled = self.settle_by(marks, Pass::Waiting, &HashSet::default());
        if self.survey.is_some() {
            self.settle_rest(marks, Finish::Binding, settled);
            return Ok(());
        }
        settled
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
            let bare = self.settle_bare(TagResolution::Wait)?;
            let joins_changed =
                self.resolve_join_inputs(marks, crate::check::joins::JoinResolution::Known)?;
            if !updates && !bare && !joins_changed {
                return Ok(());
            }
        }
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

    /// How a module that owns `word` through `owner` can write it as a tag.
    pub(in crate::check) fn owned_word_help(
        &self,
        module: ModuleId,
        word: Symbol,
        owner: Symbol,
    ) -> String {
        let word = self.symbols.text(word);
        let prelude = [self.prelude.bool_, self.prelude.order, self.prelude.result];
        let declared = self
            .declaration(owner)
            .is_some_and(|data| data.module == module);
        let owner_name = self.symbols.spelling(owner);
        if prelude.contains(&owner) {
            format!("rename the tag: every module imports `{owner_name}.*`")
        } else if declared {
            format!(
                "rename the constructor, or, if `{owner_name}` has no methods, make it an alias of a row: `{owner_name} = [...]`"
            )
        } else {
            format!(
                "rename the tag, or import `{owner_name}` without `.*` and write `{owner_name}.{word}` for the constructor"
            )
        }
    }
}

/// Why a word cannot be a tag in a module that owns it.
pub(in crate::check) const OWNED_WORDS_NOTE: &str =
    "a module's own constructors, and those it imports with `.*`, own their words throughout it";
