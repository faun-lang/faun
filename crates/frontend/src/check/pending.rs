//! What inference holds until a type decides it: a method call until its
//! receiver is known, a word a declaration claims until its position's
//! type chooses the tag or the constructor, an update until its copied
//! name's type says whether it is a wrapper, and a numeral until its type
//! is. Each is settled once unification has said what it can, at the end
//! of a binding, a clause, or a group of definitions inferred together.

use crate::ast::Arrow;
use crate::literal::{IntegerLiteral, Notation, Sign};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::cause::{Callee, Cause, TypedSpan};
use super::comparison::Compared;
use super::joins::is_never;
use super::render::{TypePair, show, show_pair};
use super::unify::{Scheme, free_variables, replaced, ty_embeds};
use super::{
    Bound, CallMismatch, Checker, ComponentUse, FUNCTION_USE_NOTE, Finish, Marks, MethodImpl,
    MethodSource, NumeralOperation, PendingMethod, PendingNumeral, PendingTag, Places, Reach,
    TagPosition, apply_signature, extra_arguments, missing_arguments,
};
use super::{
    BoundMember, BoundSite, Defaulted, ExpressionSite, MethodCall, MethodName, ModuleSite,
    Requirement, RestFlow, SuppliedArguments, Ty, View,
};
use crate::blessed::{self, NumeralType};
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError, counted, defect, given};
use crate::hir as h;
use crate::{ModuleId, Symbol};

/// A written literal or a conversion required by an inferred bound.
struct DefaultCandidate {
    site: ModuleSite,
    written: ModuleSite,
    ty: Ty,
    decimal: bool,
    sign: Sign,
}

/// A record a declared type holds in a constructor's fields.
struct ConstructorRecord {
    constructor: Symbol,
    /// Its first field, in the order of their names.
    first: Option<Symbol>,
}

/// How far a pass over pending methods goes with one whose receiver is
/// not yet known.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Pass {
    /// Partway through a definition: it waits, as what follows may say
    /// what the receiver is.
    Waiting,
    /// Before a numeral takes its default: a numeral's receiver is the one
    /// numeral type whose method fits, unless the receiver is generic.
    Choosing,
    /// The last: what is left is chosen, a bound, or rejected.
    Final,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TagResolution {
    Wait,
    Default,
}

impl Checker<'_> {
    /// A word a declaration owns, whose position's type will choose among
    /// its owners.
    pub(super) fn defer_tag(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        dual: &h::Dual,
        fields: Option<Vec<Ty>>,
        field_sites: Vec<ExpressionSite>,
    ) -> Ty {
        let result = self.env.infer.fresh();
        self.work.pending_tags.push(PendingTag {
            module,
            span,
            dual: dual.clone(),
            fields,
            field_sites,
            position: TagPosition::Expression,
            result,
            resolved: false,
        });
        result
    }

    /// A pending word's field flowing into the type its reading gives it:
    /// widened where it is written in an expression and the reading's type
    /// is a row a caller may widen, unified otherwise.
    fn field_flows(
        &mut self,
        pending: &PendingTag,
        at: usize,
        field: &Ty,
        expected_type: &Ty,
    ) -> Result<(), PassError> {
        let module = pending.module;
        let Some(&ExpressionSite { site, span }) = pending.field_sites.get(at) else {
            return self
                .unify_at(module, pending.span, field, expected_type)
                .map_err(|error| self.explain_recorded(error, pending.at(), None));
        };
        let subsumption = self
            .env
            .infer
            .subsume(field, expected_type)
            .map_err(|reason| {
                let error = self.mismatch(module, span, field, expected_type, &reason);
                self.explain_recorded(error, ModuleSite { module, span }, None)
            })?;
        let flow = RestFlow {
            site,
            module,
            span,
            actual: *field,
            expected: *expected_type,
        };
        self.record_subsumption(subsumption, flow);
        Ok(())
    }

    /// A value of any row holding `label` with these fields: open, so it
    /// flows to whatever handles more.
    pub(super) fn tag(&mut self, label: Symbol, fields: Vec<Ty>) -> Ty {
        Ty::variants(vec![(label, fields)], Some(self.env.infer.fresh_produced()))
    }

    /// A call of `name` on `receiver`, a method's where the member is
    /// written at a place, and otherwise an operator's.
    pub(super) fn method(
        &mut self,
        module: ModuleId,
        site: ExpressionSite,
        MethodName {
            receiver,
            name,
            member,
        }: MethodName<'_>,
        arguments: &[h::Expr],
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let places = Places {
            receiver: receiver.span,
            member,
            arguments: arguments.iter().map(|argument| argument.span).collect(),
        };
        let marks = self.marks();
        let receiver_type = self.expr(module, receiver, locals)?;
        let mut argument_types = Vec::with_capacity(arguments.len());
        for (at, argument) in arguments.iter().enumerate() {
            let ty = self.expr(module, argument, locals)?;
            let cause = member.map_or(
                Cause::Equal(TypedSpan {
                    span: receiver.span,
                    ty: receiver_type,
                }),
                |member| Callee::method(member, None).argument(at, arguments.len()),
            );
            self.record_cause(module, argument, &ty, cause);
            if member.is_none() {
                let operand = TypedSpan {
                    span: argument.span,
                    ty,
                };
                self.record_cause(module, receiver, &receiver_type, Cause::Equal(operand));
            }
            argument_types.push(ty);
        }
        if self.prelude.equals == Some(name)
            && let ([argument], [argument_type]) = (arguments, argument_types.as_slice())
        {
            // The sides must meet the tags that each can have.
            self.settle(marks)?;
            let left = Compared {
                expression: receiver,
                ty: receiver_type,
            };
            let right = Compared {
                expression: argument,
                ty: *argument_type,
            };
            self.check_comparison(module, left, right)?;
        }
        Ok(self.defer_method(
            module,
            site,
            MethodCall {
                receiver: receiver_type,
                name,
                arguments: argument_types,
                reach: Reach::Called,
                places: Some(places),
            },
        ))
    }

    pub(super) fn defer_method(
        &mut self,
        module: ModuleId,
        ExpressionSite { site, span }: ExpressionSite,
        MethodCall {
            receiver,
            name,
            arguments,
            reach,
            places,
        }: MethodCall,
    ) -> Ty {
        let result = self.env.infer.fresh();
        self.work.pending_methods.push(PendingMethod {
            site: Some(site),
            module,
            span,
            name,
            receiver,
            arguments,
            result,
            reach,
            resolved: false,
            required_by: None,
            parent_requirement: None,
            numeral: None,
            origin: None,
            block: self.work.block,
            defaulted: None,
            places,
            shown: self
                .sites
                .is_shown(site)
                .then_some(self.work.pending_methods.len()),
        });
        result
    }

    /// Owe, where `definition` is used, the bounds its scheme has, at the
    /// variables this use instantiated it with.
    pub(super) fn oblige(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        definition: Symbol,
        replacements: &HashMap<u32, Ty>,
    ) -> Result<(), PassError> {
        let Some(bounds) = self.env.bounds.get(&definition).cloned() else {
            self.work.component_uses.push(ComponentUse {
                site: ModuleSite { module, span },
                definition,
            });
            return Ok(());
        };
        for bound in bounds {
            let bound = bound.substituted(replacements);
            let View::Function(parameters, result) = bound.ty.view() else {
                continue;
            };
            let skipped = usize::from(bound.reach != Reach::Type);
            let required_ty = self.env.infer.resolve(Ty::function(
                std::iter::once(bound.owner)
                    .chain(parameters.iter().skip(skipped).copied())
                    .collect(),
                bound.ty.arrow(),
                result,
            ));
            let Some(repeats) = self.requirement_repeats(
                bound.member,
                definition,
                &required_ty,
                ModuleSite { module, span },
            )?
            else {
                continue;
            };
            self.work.pending_methods.push(PendingMethod {
                site: None,
                module,
                span,
                name: bound.member,
                receiver: bound.owner,
                arguments: parameters.iter().skip(skipped).copied().collect(),
                result,
                reach: bound.reach,
                resolved: false,
                required_by: Some(Requirement {
                    definition,
                    through: bound.through,
                    repeats,
                }),
                parent_requirement: self.work.resolving_requirement,
                numeral: bound.numeral,
                origin: bound.origin,
                block: None,
                defaulted: None,
                places: None,
                shown: self
                    .work
                    .resolving_requirement
                    .and_then(|index| self.work.pending_methods[index].shown),
            });
        }
        Ok(())
    }

    /// Count the repeats on the chain of requirements that leads to this one,
    /// which is `None` if the chain already contains it. A requirement that
    /// comes back at a larger type would grow each time, and is rejected.
    fn requirement_repeats(
        &self,
        member: Symbol,
        definition: Symbol,
        required_ty: &Ty,
        ModuleSite { module, span }: ModuleSite,
    ) -> Result<Option<usize>, PassError> {
        let mut inherited = None;
        let mut repeated = None;
        let mut parent_requirement = self.work.resolving_requirement;
        while let Some(index) = parent_requirement {
            let pending = &self.work.pending_methods[index];
            parent_requirement = pending.parent_requirement;
            let Some(requirement) = pending.required_by else {
                continue;
            };
            inherited.get_or_insert(requirement.repeats);
            if pending.name == member && requirement.definition == definition {
                let earlier = self.env.infer.resolve(Ty::function(
                    std::iter::once(pending.receiver)
                        .chain(pending.arguments.iter().copied())
                        .collect(),
                    Arrow::of_name(self.symbols.text(pending.name)),
                    pending.result,
                ));
                if earlier == *required_ty {
                    return Ok(None);
                }
                if ty_embeds(earlier, required_ty) {
                    let name = self.symbols.spelling(member);
                    return Err(PassError::at(
                        module,
                        span,
                        format!("this call needs `{name}` at larger and larger types"),
                    )
                    .note(format!("each `{name}` needs another, through its `where`"))
                    .help("write the bound with types no larger than the method's own"));
                }
                if ty_embeds(without_names(earlier), without_names(*required_ty)) {
                    repeated = Some(pending);
                }
            }
        }
        let inherited = inherited.unwrap_or(0);
        match repeated {
            Some(pending) if inherited == REQUIREMENT_REPEATS => Err(self.undecided(pending)),
            Some(_) => Ok(Some(inherited + 1)),
            None => Ok(Some(inherited)),
        }
    }

    pub(super) const fn marks(&self) -> Marks {
        Marks {
            methods: self.work.pending_methods.len(),
            numerals: self.work.pending_numerals.len(),
            tags: self.work.pending_tags.len(),
            updates: self.work.pending_updates.len(),
            closings: self.work.pending_closings.len(),
            function_inputs: self.work.function_inputs.len(),
            join_inputs: self.work.pending_join_inputs.len(),
        }
    }

    /// Settle what the stretch since `marks` left pending, as `finish`
    /// asks. A value it built that stores a function is rejected first,
    /// whatever else settling found: a function stored and never called
    /// leaves its own types undecided, which is no fault of its own.
    pub(super) fn finish_pending(
        &mut self,
        marks: Marks,
        finish: Finish<'_>,
    ) -> Result<(), PassError> {
        let finished = self.settle_pending(marks, finish);
        self.stored_function(marks.function_inputs)?;
        finished
    }

    /// The first expression since `function_inputs` passed a function that builds
    /// a value holding one: a record, tuple, list or tag written with it,
    /// or what a generic definition answers from it. A function answered
    /// is left to specialization, which also catches one whose type is
    /// known only there.
    fn stored_function(&self, function_inputs: usize) -> Result<(), PassError> {
        for inputs in &self.work.function_inputs[function_inputs..] {
            let resolved = self.env.infer.resolve(inputs.ty);
            if matches!(resolved.view(), View::Function(..)) || !contains_function(&resolved) {
                continue;
            }
            let has_function_input = inputs
                .types
                .iter()
                .any(|ty| matches!(self.env.infer.resolve(ty).view(), View::Function(..)));
            if !has_function_input {
                continue;
            }
            let shown = show(resolved, &self.names);
            let message = "this value cannot contain a function";
            return Err(PassError::at(inputs.module, inputs.span, message)
                .label(format!("this is a `{shown}`"))
                .note(FUNCTION_USE_NOTE));
        }
        Ok(())
    }

    /// [`Self::finish_pending`]'s settling, before what it built is looked at.
    fn settle_pending(&mut self, marks: Marks, finish: Finish<'_>) -> Result<(), PassError> {
        let (pass, open) = match finish {
            Finish::Binding => (Pass::Waiting, HashSet::default()),
            Finish::Signed => (Pass::Choosing, HashSet::default()),
            Finish::Unsigned(types, names) => {
                (Pass::Choosing, self.generic_variables(types, names))
            }
        };
        if matches!(finish, Finish::Binding) {
            self.settle_known(marks, pass, &open)?;
            self.settle_owned(marks, pass, &open)?;
            return self.finish_binding(marks);
        }
        self.resolve_constructors(marks, pass, &open)?;
        if self.settle_bare(TagResolution::Default)? {
            self.settle_by(marks, pass, &open)?;
        }
        let generic = self.link_generic_shapes(marks, finish)?;
        let held = self.held_variables(marks.methods);
        let mut generic = self.default_numerals(marks, generic, &held)?;
        generic.retain(|variable| !held.contains(variable));
        self.defer_generic_numerals(marks.numerals, &generic)?;
        let waiting = generic.union(&held).copied().collect();
        self.settle_methods(marks.methods, Pass::Final, &waiting)?;
        let held = self.held_variables(marks.methods);
        self.hold_methods(marks.methods, &held);
        self.elaborate_numerals(marks.numerals, &held)?;
        let closings = self.work.pending_closings.split_off(marks.closings);
        for closing in closings {
            self.close_rows(&closing.ty, closing.rows)
                .map_err(|message| PassError::at(closing.module, closing.span, message))?;
        }
        self.settle_rest_flows()
    }

    /// Settle what unification and the joins already decide.
    fn settle_known(
        &mut self,
        marks: Marks,
        pass: Pass,
        open: &HashSet<u32>,
    ) -> Result<(), PassError> {
        self.settle_by(marks, pass, open)?;
        // A way into a join whose type nothing decided answers the join's
        // type.
        if self.resolve_join_inputs(marks, super::joins::JoinResolution::Flush)? {
            self.settle_by(marks, pass, open)?;
        }
        Ok(())
    }

    /// A word one type owns, or a block's own word, whose position nothing
    /// typed: that type's constructor, before a numeral takes its default,
    /// so `W(3)` builds a `W` whatever `3` is. One at a time, since each can
    /// type another's position.
    fn settle_owned(
        &mut self,
        marks: Marks,
        pass: Pass,
        open: &HashSet<u32>,
    ) -> Result<(), PassError> {
        while let Some(index) = (marks.tags..self.work.pending_tags.len()).find(|&index| {
            let pending = &self.work.pending_tags[index];
            !pending.resolved && (pending.dual.home.is_some() || pending.dual.candidates.len() == 1)
        }) {
            let pending = self.work.pending_tags[index].clone();
            self.settle_nominal(&pending)?;
            self.work.pending_tags[index].resolved = true;
            self.settle_by(marks, pass, open)?;
        }
        Ok(())
    }

    /// At the end of a definition, a word that several types own must have
    /// had one of them chosen by its uses. A binding leaves the choice to
    /// the rest of the definition.
    fn resolve_constructors(
        &mut self,
        marks: Marks,
        pass: Pass,
        open: &HashSet<u32>,
    ) -> Result<(), PassError> {
        self.settle_known(marks, pass, open)?;
        self.settle_owned(marks, pass, open)?;
        if let Some(pending) = self.work.pending_tags[marks.tags..]
            .iter()
            .find(|pending| !pending.resolved)
        {
            return Err(self.undecided_word(pending));
        }
        Ok(())
    }

    fn link_generic_shapes(
        &mut self,
        marks: Marks,
        finish: Finish<'_>,
    ) -> Result<HashSet<u32>, PassError> {
        let Finish::Unsigned(types, names) = finish else {
            return Ok(HashSet::default());
        };
        let generic = self.generic_variables(types, names);
        self.link_shapes(marks.methods, &generic);
        self.settle_by(marks, Pass::Choosing, &generic)?;
        Ok(generic)
    }

    fn default_numerals(
        &mut self,
        marks: Marks,
        mut generic: HashSet<u32>,
        held: &HashSet<u32>,
    ) -> Result<HashSet<u32>, PassError> {
        // Only spread genericity when there is a potential default. A method
        // on a generic receiver can keep its argument generic too.
        if !generic.is_empty() && self.next_default(marks, &generic).is_some() {
            self.spread_generic(marks.methods, &mut generic);
        }
        // A top-level value's numerals wait for the program's uses of it.
        let waiting: HashSet<u32> = generic.union(held).copied().collect();
        // Settle one default at a time. In `-2 < 1`, choosing Int for -2
        // also decides the type of 1.
        while let Some(candidate) = self.next_default(marks, &waiting) {
            let default = match (candidate.decimal, self.prelude.floats.first()) {
                (true, Some(float)) => Ty::named(float.ty, Vec::new()),
                (true, None) => return Err(defect("the prelude has no float").at(candidate.site)),
                (false, _) if candidate.sign.is_negative() => {
                    Ty::named(self.prelude.int, Vec::new())
                }
                (false, _) => Ty::named(self.prelude.nat, Vec::new()),
            };
            let marked = self.mark_defaulted(marks.methods, candidate.written, &default);
            self.unify_at(
                candidate.site.module,
                candidate.site.span,
                &candidate.ty,
                &default,
            )?;
            self.settle_by(marks, Pass::Choosing, &generic)?;
            self.unmark(&marked);
        }
        Ok(generic)
    }

    fn next_default(&self, marks: Marks, generic: &HashSet<u32>) -> Option<DefaultCandidate> {
        let undecided = |ty| matches!(self.env.infer.resolve(ty).view(), View::Var(id) if !generic.contains(&id));
        for sign in [Sign::Negative, Sign::Nonnegative] {
            let written = self.work.pending_numerals[marks.numerals..]
                .iter()
                .find(|literal| !literal.resolved && literal.sign == sign && undecided(literal.ty));
            if let Some(literal) = written {
                let site = ModuleSite {
                    module: literal.module,
                    span: literal.span,
                };
                return Some(DefaultCandidate {
                    site,
                    written: site,
                    ty: literal.ty,
                    decimal: literal.scale.is_some(),
                    sign,
                });
            }
            let conversion = self.work.pending_methods[marks.methods..]
                .iter()
                .find(|method| {
                    !method.resolved
                        && method.numeral.is_some()
                        && (method.numeral == Some(NumeralOperation::Negation))
                            == sign.is_negative()
                        && undecided(method.receiver)
                });
            if let Some(method) = conversion {
                let site = ModuleSite {
                    module: method.module,
                    span: method.span,
                };
                return Some(DefaultCandidate {
                    site,
                    written: method.origin.unwrap_or(site),
                    ty: method.receiver,
                    decimal: self.requires_decimal(marks.methods, &method.receiver),
                    sign,
                });
            }
        }
        None
    }

    /// Keep the members from `start` that wait on a top-level value's
    /// types, for when every definition is checked.
    fn hold_methods(&mut self, start: usize, held: &HashSet<u32>) {
        let methods = &self.work.pending_methods;
        let touches = |ty: Ty| {
            free_variables(self.env.infer.resolve(ty))
                .iter()
                .any(|variable| held.contains(variable))
        };
        let mut kept: Vec<usize> = self
            .work
            .held_methods
            .iter()
            .copied()
            .chain(start..methods.len())
            .filter(|&index| {
                let pending = &methods[index];
                !pending.resolved
                    && (index < start || touches(pending.receiver) || touches(pending.result))
            })
            .collect();
        kept.sort_unstable();
        kept.dedup();
        self.work.held_methods = kept;
    }

    /// Settle what waited on the top-level values once every definition is
    /// checked, so each value has the type its uses agree on, and a numeral
    /// that no use decides takes its default.
    pub(super) fn settle_held(&mut self) -> Result<(), PassError> {
        if self.work.held.is_empty() {
            return Ok(());
        }
        let held_methods: HashSet<usize> = self.work.held_methods.iter().copied().collect();
        // What waits on nothing held is a bound of a generic definition.
        for (index, pending) in self.work.pending_methods.iter_mut().enumerate() {
            if !held_methods.contains(&index) {
                pending.resolved = true;
            }
        }
        self.work.held.clear();
        self.work.held_methods.clear();
        let marks = Marks {
            methods: 0,
            numerals: 0,
            ..self.marks()
        };
        self.finish_pending(marks, Finish::Signed)
    }

    fn defer_generic_numerals(
        &mut self,
        start: usize,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        for index in start..self.work.pending_numerals.len() {
            let numeral = &self.work.pending_numerals[index];
            if numeral.resolved {
                continue;
            }
            let deferred = match self.env.infer.resolve(numeral.ty).view() {
                View::Rigid(_) => true,
                View::Var(variable) => generic.contains(&variable),
                _ => false,
            };
            if deferred {
                self.defer_numeral(&numeral.clone())?;
                self.work.pending_numerals[index].resolved = true;
            }
        }
        Ok(())
    }

    fn elaborate_numerals(&mut self, start: usize, held: &HashSet<u32>) -> Result<(), PassError> {
        for index in start..self.work.pending_numerals.len() {
            let numeral = &self.work.pending_numerals[index];
            if numeral.resolved || self.is_held(numeral.ty, held) {
                continue;
            }
            let numeral = self.work.pending_numerals[index].clone();
            self.elaborate(&numeral)?;
            self.work.pending_numerals[index].resolved = true;
        }
        Ok(())
    }
}

/// How many requirements on one chain may repeat an earlier one at other unknown
/// types. What else is inferred can still end the chain, so the first repeat is
/// not an error. By Kruskal's tree theorem, an endless chain reaches any limit.
/// Chains branch, so the work is exponential in the limit, which is small.
const REQUIREMENT_REPEATS: usize = 6;

/// Replaces every unknown type by the same one.
fn without_names(ty: Ty) -> Ty {
    replaced(ty, &|leaf| {
        matches!(leaf.view(), View::Var(_)).then(|| Ty::var(0))
    })
}

mod methods;
mod numerals;
mod tags;

pub(super) use tags::OWNED_WORDS_NOTE;

/// Whether an inferred type holds a function anywhere, itself included.
fn contains_function(ty: &Ty) -> bool {
    matches!(ty.view(), View::Function(..)) || ty.parts().iter().any(contains_function)
}

/// Where the argument at `at`, the receiver first, is written.
fn argument_at(pending: &PendingMethod, at: usize) -> Option<crate::ast::Span> {
    let places = pending.places.as_ref()?;
    places.arguments.get(at.checked_sub(1)?).copied()
}
