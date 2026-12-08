//! What inference holds until a type decides it: a method call until its
//! receiver is known, a word a declaration claims until its position's
//! type chooses the tag or the constructor, and a numeral until its type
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
    Reading, TagPosition, apply_signature, extra_arguments, failure, missing_arguments,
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
    /// Before a numeral takes its default: it is the one type in scope
    /// whose method fits, unless the receiver is generic.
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
    /// A claimed word at a position whose type will decide its reading.
    pub(super) fn defer_tag(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        dual: &h::Dual,
        fields: Option<Vec<Ty>>,
        field_sites: Vec<ExpressionSite>,
    ) -> Ty {
        let result = self.infer.fresh();
        self.pending_tags.push(PendingTag {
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
        let subsumption = self.infer.subsume(field, expected_type).map_err(|reason| {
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
        Ty::variants(vec![(label, fields)], Some(self.infer.fresh_produced()))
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
        let result = self.infer.fresh();
        self.pending_methods.push(PendingMethod {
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
            defaulted: None,
            places,
            shown: self
                .sites
                .is_shown(site)
                .then_some(self.pending_methods.len()),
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
        let Some(bounds) = self.bounds.get(&definition).cloned() else {
            self.component_uses.push(ComponentUse {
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
            let required_ty = self.infer.resolve(Ty::function(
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
            self.pending_methods.push(PendingMethod {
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
                parent_requirement: self.resolving_requirement,
                numeral: bound.numeral,
                origin: bound.origin,
                defaulted: None,
                places: None,
                shown: self
                    .resolving_requirement
                    .and_then(|index| self.pending_methods[index].shown),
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
        let mut parent_requirement = self.resolving_requirement;
        while let Some(index) = parent_requirement {
            let pending = &self.pending_methods[index];
            parent_requirement = pending.parent_requirement;
            let Some(requirement) = pending.required_by else {
                continue;
            };
            inherited.get_or_insert(requirement.repeats);
            if pending.name == member && requirement.definition == definition {
                let earlier = self.infer.resolve(Ty::function(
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
                    return Err(failure(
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
            methods: self.pending_methods.len(),
            numerals: self.pending_numerals.len(),
            tags: self.pending_tags.len(),
            closings: self.pending_closings.len(),
            function_inputs: self.function_inputs.len(),
            join_inputs: self.pending_join_inputs.len(),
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
        for inputs in &self.function_inputs[function_inputs..] {
            let resolved = self.infer.resolve(inputs.ty);
            if matches!(resolved.view(), View::Function(..)) || !contains_function(&resolved) {
                continue;
            }
            let has_function_input = inputs
                .types
                .iter()
                .any(|ty| matches!(self.infer.resolve(ty).view(), View::Function(..)));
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
        let (method_start, numeral_start) = (marks.methods, marks.numerals);
        // Once its definition is done, a receiver nothing typed is the one
        // type in scope whose method fits, before anything takes a default,
        // so `'a'.is_digit()` reads its numeral as a `U8`; a generic one
        // stays open, and is a bound. A binding leaves it to its definition.
        let (pass, open) = match finish {
            Finish::Binding => (Pass::Waiting, HashSet::default()),
            Finish::Signed => (Pass::Choosing, HashSet::default()),
            Finish::Unsigned(types, names) => {
                (Pass::Choosing, self.generic_variables(types, names))
            }
        };
        self.settle_by(marks, pass, &open)?;
        // A way into a join whose type nothing decided answers the join's
        // type, before anything takes a default.
        if self.resolve_join_inputs(marks, super::joins::JoinResolution::Flush)? {
            self.settle_by(marks, pass, &open)?;
        }
        // A word nothing decided takes its one declared reading, before a
        // numeral does its default: `W(3)` builds a `W`, whatever `3` is.
        // One at a time, since reading one may prove another's position a
        // tag row.
        while let Some(index) = (marks.tags..self.pending_tags.len()).find(|&index| {
            let pending = &self.pending_tags[index];
            !pending.resolved && pending.dual.candidates.len() == 1
        }) {
            let pending = self.pending_tags[index].clone();
            self.settle_nominal(&pending)?;
            self.pending_tags[index].resolved = true;
            self.settle_by(marks, pass, &open)?;
        }
        if let Some(pending) = self.pending_tags[marks.tags..]
            .iter()
            .find(|pending| !pending.resolved)
        {
            return Err(self.ambiguous(pending));
        }
        if matches!(finish, Finish::Binding) {
            return self.finish_binding(marks);
        }
        if self.settle_bare(TagResolution::Default)? {
            self.settle_by(marks, pass, &open)?;
        }
        let mut generic = match finish {
            Finish::Unsigned(types, names) => {
                let generic = self.generic_variables(types, names);
                self.link_shapes(method_start, &generic);
                self.settle_by(marks, pass, &generic)?;
                generic
            }
            _ => HashSet::default(),
        };
        let is_generic = |checker: &Self, generic: &HashSet<u32>, ty: &Ty| matches!(checker.infer.resolve(ty).view(), View::Var(variable) if generic.contains(&variable));
        // Spread once, before the first default: nothing to spread from
        // where nothing is generic.
        let mut spread = generic.is_empty();
        // A numeral nothing typed takes its default one at a time, a
        // negative one first since only `Int` holds it, and what that
        // settles may type the rest: in `-2 < 1` the `1` is compared with an
        // `Int`, so it is one. A numeral a definition used here carries in
        // is owed as its type's `from_nat`, `of_decimal` or `neg`, and takes
        // its default as a written one does: `t = 200` used where nothing
        // types it is a `Nat`. One whose type only a generic receiver's
        // member reaches is as generic as the receiver, as the bound on it
        // says: in `fail!(host) -> host.exit!(1)` the `1` is whatever
        // `exit!` takes where `host` is known.
        loop {
            let undecided = |sign: Sign| {
                (numeral_start..self.pending_numerals.len()).find(|&index| {
                    let numeral = &self.pending_numerals[index];
                    !numeral.resolved
                        && numeral.sign == sign
                        && matches!(self.infer.resolve(numeral.ty).view(), View::Var(_))
                        && !is_generic(self, &generic, &numeral.ty)
                })
            };
            let conversion = |sign: Sign| {
                (method_start..self.pending_methods.len()).find(|&index| {
                    let pending = &self.pending_methods[index];
                    pending.numeral.is_some()
                        && !pending.resolved
                        && (pending.numeral == Some(NumeralOperation::Negation))
                            == sign.is_negative()
                        && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_))
                        && !is_generic(self, &generic, &pending.receiver)
                })
            };
            // Where it stands, its type, whether it is a decimal, and
            // where it is written.
            let next = |sign: Sign| {
                let written = undecided(sign).map(|index| {
                    let numeral = &self.pending_numerals[index];
                    let decimal = numeral.scale.is_some();
                    let at = ModuleSite {
                        module: numeral.module,
                        span: numeral.span,
                    };
                    (numeral.module, numeral.span, numeral.ty, decimal, at)
                });
                let carried = || {
                    let pending = &self.pending_methods[conversion(sign)?];
                    let ty = pending.receiver;
                    let decimal = self.requires_decimal(method_start, &ty);
                    let at = pending.origin.unwrap_or(ModuleSite {
                        module: pending.module,
                        span: pending.span,
                    });
                    Some((pending.module, pending.span, ty, decimal, at))
                };
                written.or_else(carried)
            };
            let negative = next(Sign::Negative);
            let negated = negative.is_some();
            let Some((module, span, ty, decimal, written)) =
                negative.or_else(|| next(Sign::Nonnegative))
            else {
                break;
            };
            if !spread {
                spread = true;
                self.spread_generic(method_start, &mut generic);
                continue;
            }
            let default = match (decimal, self.prelude.floats.first()) {
                (true, Some(float)) => Ty::named(float.ty, Vec::new()),
                (true, None) => {
                    return Err(defect("the prelude has no float").at(ModuleSite { module, span }));
                }
                (false, _) if negated => Ty::named(self.prelude.int, Vec::new()),
                (false, _) => Ty::named(self.prelude.nat, Vec::new()),
            };
            let marked = self.mark_defaulted(method_start, written, &default);
            self.unify_at(module, span, &ty, &default)?;
            self.settle_by(marks, pass, &generic)?;
            self.unmark(&marked);
        }
        for index in numeral_start..self.pending_numerals.len() {
            let numeral = self.pending_numerals[index].clone();
            // A signature's variable is as generic as one inferred: the
            // numeral owes the same members, which its `where` gives.
            let signed = matches!(self.infer.resolve(numeral.ty).view(), View::Rigid(_));
            if !numeral.resolved && (signed || is_generic(self, &generic, &numeral.ty)) {
                self.defer_numeral(&numeral)?;
                self.pending_numerals[index].resolved = true;
            }
        }
        self.settle_methods(method_start, Pass::Final, &generic)?;
        for index in numeral_start..self.pending_numerals.len() {
            let numeral = self.pending_numerals[index].clone();
            if numeral.resolved {
                continue;
            }
            self.elaborate(&numeral)?;
            self.pending_numerals[index].resolved = true;
        }
        let closings = self.pending_closings.split_off(marks.closings);
        for closing in closings {
            self.close_rows(&closing.ty, closing.rows)
                .map_err(|message| failure(closing.module, closing.span, message))?;
        }
        self.settle_rest_flows()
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

/// Whether an inferred type holds a function anywhere, itself included.
fn contains_function(ty: &Ty) -> bool {
    matches!(ty.view(), View::Function(..)) || ty.parts().iter().any(contains_function)
}

/// Where the argument at `at`, the receiver first, is written.
fn argument_at(pending: &PendingMethod, at: usize) -> Option<crate::ast::Span> {
    let places = pending.places.as_ref()?;
    places.arguments.get(at.checked_sub(1)?).copied()
}
