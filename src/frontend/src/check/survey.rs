//! Checks a program that may not compile, for an editor.
//!
//! A wrong expression gets a new unknown type. A wrong pattern binds its names,
//! each with a new unknown type. A requirement that can't be met is dropped.
//! The code around each of these is still checked. The errors aren't reported
//! here, because a compile reports them.

use rustc_hash::FxHashMap as HashMap;

use super::render::{TypeNames, show};
use super::{
    Checker, Environment, Finish, InferredBound, InferredScheme, Marks, MethodSource, PassError,
    Scheme, Ty, TypeVariable, View, collect_pattern_locals, h, n,
};
use crate::context::Context;
use crate::{ModuleId, Symbol, Symbols};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ClauseLocal {
    clause: h::SiteId,
    local: h::LocalId,
}

/// The member that an access selects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Selected {
    Method(Symbol),
    Field,
}

/// A type's member that a program can write after `value.`.
#[derive(Clone, Debug)]
pub struct Member {
    pub name: Symbol,
    /// `None` for a field, or for a method that a `where` requires.
    pub method: Option<Symbol>,
    /// The type of a method includes the receiver.
    pub ty: Ty,
}

/// The types of a program that may not compile.
#[derive(Default)]
pub struct Surveyed {
    environment: Environment,
    data: HashMap<Symbol, n::Data>,
    expressions: HashMap<h::SiteId, Ty>,
    locals: HashMap<ClauseLocal, Ty>,
    selected: HashMap<h::SiteId, Selected>,
    /// The names that signatures give to the type variables of their
    /// definitions.
    variables: HashMap<Ty, Symbol>,
    bounds: Vec<super::Bound>,
    /// Whether an error caused anything to be left out.
    has_errors: bool,
}

impl std::fmt::Debug for Surveyed {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Surveyed")
            .field("environment", &self.environment)
            .finish_non_exhaustive()
    }
}

/// The types found so far. Those in `locals` can still change, so they are
/// resolved only when the code they belong to is settled.
#[derive(Default)]
pub(super) struct Survey {
    locals: Vec<(ClauseLocal, Ty)>,
    found: Surveyed,
}

/// Checks `program`, which may have errors, in the scope of `earlier`.
pub(crate) fn survey(
    program: &n::Program,
    cx: &Context,
    environment: Environment,
    earlier: &HashMap<Symbol, n::Data>,
) -> Surveyed {
    let (mut checker, errors) = Checker::declare_program(environment, program, earlier, cx);
    checker.survey = Some(Survey::default());
    let mut found = checker.survey_program();
    found.has_errors |= errors.finish().is_err();
    let data = earlier.iter().chain(&program.data);
    found.data = data.map(|(&name, data)| (name, data.clone())).collect();
    found
}

impl Checker<'_> {
    fn survey_program(mut self) -> Surveyed {
        let definitions = self.definitions();
        if self.check_definitions(&definitions).is_err() {
            self.note_error();
        }
        self.observe_types();
        let survey = self.survey.take().unwrap_or_default();
        Surveyed {
            environment: self.env,
            ..survey.found
        }
    }

    pub(super) fn or_fresh(&mut self, inferred: Result<Ty, PassError>) -> Result<Ty, PassError> {
        match inferred {
            Err(_) if self.survey.is_some() => {
                self.note_error();
                Ok(self.env.infer.fresh())
            }
            inferred => inferred,
        }
    }

    pub(super) const fn note_error(&mut self) {
        if let Some(survey) = &mut self.survey {
            survey.found.has_errors = true;
        }
    }

    pub(super) fn bind_the_rest(&mut self, pattern: &h::Pattern, locals: &mut [Option<Scheme>]) {
        let mut bound = Vec::new();
        collect_pattern_locals(pattern, &mut bound);
        for local in bound {
            if locals[local.index()].is_none() {
                locals[local.index()] = Some(Scheme {
                    variables: Vec::new(),
                    ty: self.env.infer.fresh(),
                });
            }
        }
    }

    pub(super) fn observe_local(&mut self, local: h::LocalId, ty: Ty) {
        if let Some(survey) = &mut self.survey
            && let Some(clause) = self.work.clause_types.last()
        {
            let clause = clause.site;
            survey.locals.push((ClauseLocal { clause, local }, ty));
        }
    }

    /// Records the signature's variables and bounds, before its clauses are
    /// checked.
    pub(super) fn observe_signature(&mut self) {
        if let Some(survey) = &mut self.survey {
            let named = self.names.variables.iter();
            survey
                .found
                .variables
                .extend(named.map(|(&name, &ty)| (ty, name)));
            survey
                .found
                .bounds
                .extend(self.work.current.iter().copied());
        }
    }

    /// Records what the work so far has found, before that work is discarded.
    pub(super) fn observe_types(&mut self) {
        let Some(Survey { locals, found }) = &mut self.survey else {
            return;
        };
        let infer = &self.env.infer;
        let expressions = self.work.expression_types.iter();
        found
            .expressions
            .extend(expressions.map(|typed| (typed.site, infer.resolve(typed.ty))));
        let locals = std::mem::take(locals).into_iter();
        found
            .locals
            .extend(locals.map(|(local, ty)| (local, infer.resolve(ty))));
        let checked = &self.work.checked;
        let methods = checked.methods.iter();
        found
            .selected
            .extend(methods.map(|(&site, &method)| (site, Selected::Method(method))));
        let fields = checked.projections.keys();
        found
            .selected
            .extend(fields.map(|&site| (site, Selected::Field)));
    }

    /// Settles again after each error, without the requirement that caused it.
    pub(super) fn settle_rest(
        &mut self,
        marks: Marks,
        finish: Finish<'_>,
        mut settled: Result<(), PassError>,
    ) {
        while let Err(error) = settled {
            self.note_error();
            if !self.drop_requirement(marks, &error) {
                return;
            }
            settled = self.settle_pending(marks, finish);
        }
    }

    /// Drops the pending requirements at the place of `error`. Returns whether
    /// there was any requirement left to drop.
    fn drop_requirement(&mut self, marks: Marks, error: &PassError) -> bool {
        let at = |module, span| (module, span) == (error.at.module, error.at.span);
        let work = &mut self.work;
        let mut dropped = false;
        for method in &mut work.pending_methods[marks.methods..] {
            let is_dropped = !method.resolved && at(method.module, method.span);
            method.resolved |= is_dropped;
            dropped |= is_dropped;
        }
        for numeral in &mut work.pending_numerals[marks.numerals..] {
            let is_dropped = !numeral.resolved && at(numeral.module, numeral.span);
            numeral.resolved |= is_dropped;
            dropped |= is_dropped;
        }
        for update in &mut work.pending_updates[marks.updates..] {
            let is_dropped = !update.resolved && at(update.at.module, update.at.span);
            update.resolved |= is_dropped;
            dropped |= is_dropped;
        }
        // The error may mark only a part of the code that has the requirement.
        // In that case, drop the first requirement that is left.
        let mut methods = work.pending_methods[marks.methods..].iter_mut();
        if !dropped && let Some(method) = methods.find(|method| !method.resolved) {
            method.resolved = true;
            return true;
        }
        dropped
    }
}

impl Surveyed {
    pub(crate) fn expression(&self, site: h::SiteId) -> Option<Ty> {
        self.expressions.get(&site).copied()
    }

    pub(crate) fn local(&self, clause: h::SiteId, local: h::LocalId) -> Option<Ty> {
        self.locals.get(&ClauseLocal { clause, local }).copied()
    }

    pub(crate) fn selected(&self, site: h::SiteId) -> Option<Selected> {
        self.selected.get(&site).copied()
    }

    /// Returns pairs of identities that inference found to belong to the same
    /// label.
    pub(crate) fn merged_labels(&self) -> &[(Symbol, Symbol)] {
        let labels = self.environment.infer.labels.as_deref();
        labels.map_or(&[], |labels| &labels.merged)
    }

    /// Returns whether inference is sure to have found every label. An error,
    /// for example, can hide some.
    pub(crate) fn has_all_labels(&self) -> bool {
        let Environment { infer, values, .. } = &self.environment;
        let schemes = values.values().map(|scheme| scheme.ty);
        let types = self.expressions.values().chain(self.locals.values());
        let is_missed = infer.labels.as_ref().is_none_or(|labels| labels.is_missed);
        !self.has_errors && !is_missed && infer.are_labelled(schemes.chain(types.copied()))
    }

    /// Returns the type of a definition, a method or a constructor.
    #[must_use]
    pub fn scheme(&self, name: Symbol) -> Option<InferredScheme> {
        let environment = &self.environment;
        let values = environment.values.get(&name);
        let scheme = values.or_else(|| environment.constructors.get(&name))?;
        let bounds = environment.bounds.get(&name).into_iter().flatten();
        Some(InferredScheme {
            bounds: bounds
                .map(|bound| InferredBound {
                    owner: environment.infer.resolve(bound.owner),
                    member: bound.member,
                    ty: environment.infer.resolve(bound.ty),
                    reach: bound.reach,
                    numeral: bound.numeral,
                })
                .collect(),
            variables: (scheme.variables.iter())
                .map(|&index| TypeVariable {
                    index,
                    rigid: false,
                })
                .collect(),
            ty: environment.infer.resolve(scheme.ty),
        })
    }

    /// Returns `ty` as a program would write it. Its variables have the names
    /// that the signature around it gives them.
    #[must_use]
    pub fn written(&self, ty: Ty, symbols: &Symbols) -> String {
        let mut names = TypeNames::new(symbols);
        names.variables = variables_in(ty)
            .into_iter()
            .filter_map(|variable| Some((*self.variables.get(&variable)?, variable)))
            .collect();
        show(ty, &names)
    }

    /// Returns the members that code in `reader` can write after a value of
    /// type `ty` and a `.`.
    #[must_use]
    pub fn members(&self, ty: Ty, reader: ModuleId) -> Vec<Member> {
        match ty.view() {
            View::Record(fields, _) => (fields.iter())
                .map(|&(name, ty)| Member {
                    name,
                    method: None,
                    ty,
                })
                .collect(),
            View::Named(owner, _) => {
                let mut members = self.fields_of(owner, reader);
                members.extend(self.methods_of(owner));
                members
            }
            View::Rigid(_) => (self.bounds.iter())
                .filter(|bound| bound.owner == ty)
                .map(|bound| Member {
                    name: bound.member,
                    method: None,
                    ty: bound.ty,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    fn methods_of(&self, owner: Symbol) -> Vec<Member> {
        let mut methods = Vec::new();
        for (&name, implementations) in &self.environment.methods {
            let own = implementations.iter().rev().find(|method| {
                method.owner == owner && matches!(method.source, MethodSource::Definition)
            });
            let Some(own) = own else { continue };
            let ty = self.environment.infer.resolve(own.scheme.ty);
            let takes_receiver = matches!(ty.view(), View::Function([first, ..], _)
                if matches!(first.view(), View::Named(name, _) if name == owner));
            if takes_receiver {
                methods.push(Member {
                    name,
                    method: Some(own.target),
                    ty,
                });
            }
        }
        methods
    }

    fn fields_of(&self, owner: Symbol, reader: ModuleId) -> Vec<Member> {
        let is_sealed = self.data.get(&owner).is_some_and(|data| {
            let wrapper = data.representation.wrapper();
            data.module != reader && wrapper.is_some_and(|it| it.fields == h::Fields::Private)
        });
        if is_sealed {
            return Vec::new();
        }
        let mut found = Vec::new();
        for (&name, fields) in &self.environment.fields {
            let own = fields.iter().rev().find(|field| field.owner == owner);
            if let Some(own) = own
                && let View::Function(_, ty) = own.scheme.ty.view()
            {
                let method = None;
                found.push(Member { name, method, ty });
            }
        }
        found
    }

    /// Returns the name of `ty`, if it is a named type.
    #[must_use]
    pub fn named(ty: Ty) -> Option<Symbol> {
        match ty.view() {
            View::Named(name, _) => Some(name),
            _ => None,
        }
    }
}

fn variables_in(ty: Ty) -> Vec<Ty> {
    if ty.as_variable().is_some() {
        return vec![ty];
    }
    ty.parts().into_iter().flat_map(variables_in).collect()
}
