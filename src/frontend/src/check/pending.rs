//! Settles what inference can't decide right away.
//!
//! A method call waits until the type of its receiver is known. An update waits
//! until the type of the value it copies shows whether that is a wrapper. A
//! numeral waits until its type is known. Each is settled at the end of a
//! binding, a clause or a group of definitions inferred together, when
//! unification has learned all it can from that code.

use crate::ast::{Arrow, BinaryOp};
use crate::literal::{IntegerLiteral, Notation, Sign};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::cause::{Callee, Cause, TypedSpan};
use super::comparison::Compared;
use super::joins::is_never;
use super::render::{TypePair, show, show_pair};
use super::unify::{Scheme, free_variables, replaced, ty_embeds};
use super::{
    Bound, CallMismatch, Checker, ComponentUse, Finish, HeldUse, Marks, MethodImpl, MethodSource,
    NumeralOperation, PendingMethod, PendingNumeral, Places, Reach, apply_signature,
};
use super::{
    BoundMember, BoundSite, Defaulted, ExpressionSite, MethodCall, MethodName, ModuleSite,
    Requirement, Ty, View,
};
use crate::blessed::{self, NumeralType};
use crate::declarations as n;
use crate::diagnostic::{PassError, defect};
use crate::hir as h;
use crate::{ModuleId, Symbol};
use faun_diagnostics::types::Alike;
use faun_diagnostics::{function_values, methods as method_messages};

/// A literal, or the conversion of one that a bound requires, whose type is
/// unknown and can be set to the default.
struct DefaultCandidate {
    site: ModuleSite,
    written: ModuleSite,
    ty: Ty,
    decimal: bool,
    sign: Sign,
}

/// The record inside a wrapper.
struct ConstructorRecord {
    constructor: Symbol,
    /// The names of the record's fields, sorted.
    fields: Vec<Symbol>,
}

/// How to treat a pending method whose receiver has an unknown type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Pass {
    /// Partway through a definition. The method waits, because later code may
    /// decide the receiver's type.
    Waiting,
    /// Before numerals take their defaults. If the receiver is a numeral, it
    /// gets the only numeral type whose method fits. A generic receiver keeps
    /// waiting.
    Choosing,
    /// The last pass. Each method that is left is chosen, becomes a bound, or
    /// is rejected.
    Final,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TagResolution {
    Wait,
    Default,
}

impl Checker<'_> {
    /// Returns the type of the tag `label` with these fields. The row is open,
    /// so the value can be used where more tags are accepted.
    pub(super) fn tag(&mut self, label: Symbol, fields: Vec<Ty>) -> Ty {
        Ty::variants(vec![(label, fields)], Some(self.env.infer.fresh_produced()))
    }

    /// Infers a call of a method or an operator. `member` is where the method's
    /// name is written, and is `None` for an operator.
    pub(super) fn method(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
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
            same_operands: matches!(
                expression.kind,
                h::ExprKind::Binary(op, ..)
                    if !matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight)
            ),
            arguments: arguments.iter().map(|argument| argument.span).collect(),
        };
        let marks = self.marks();
        let receiver_type = self.expr(module, receiver, locals)?;
        let mut argument_types = Vec::with_capacity(arguments.len());
        for (at, argument) in arguments.iter().enumerate() {
            let ty = self.expr(module, argument, locals)?;
            let cause = member.map_or(
                Cause::Equal(
                    Alike::Operands,
                    TypedSpan {
                        span: receiver.span,
                        ty: receiver_type,
                    },
                ),
                |_| Callee::method(name, None).argument(at, arguments.len()),
            );
            if self.prelude.equals == Some(name) && arguments.len() == 1 {
                // Check the written tags now, because unification can add tags
                // to either row.
                self.settle(marks)?;
                let left = Compared {
                    expression: receiver,
                    ty: receiver_type,
                };
                let right = Compared {
                    expression: argument,
                    ty,
                };
                self.check_comparison(module, left, right)?;
            }
            if places.same_operands {
                self.expect_type(module, argument, &ty, &receiver_type, cause)
                    .map_err(|error| {
                        let operands = [(receiver.span, receiver_type), (argument.span, ty)]
                            .map(|(span, ty)| TypedSpan { span, ty });
                        self.convert_operands(error, name, operands)
                    })?;
            } else {
                self.record_cause(module, argument, &ty, cause);
            }
            if member.is_none() {
                let operand = TypedSpan {
                    span: argument.span,
                    ty,
                };
                self.record_cause(
                    module,
                    receiver,
                    &receiver_type,
                    Cause::Equal(Alike::Operands, operand),
                );
            }
            argument_types.push(ty);
        }
        Ok(self.defer_method(
            module,
            ExpressionSite {
                site: expression.site,
                span: expression.span,
            },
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
        });
        result
    }

    /// Requires the members in the bounds of `definition`, at the types it is
    /// used with here. If its bounds aren't known yet, only records the use.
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
            });
        }
        Ok(())
    }

    /// Counts how often the requirements on this chain repeat an earlier one at
    /// other unknown types.
    ///
    /// Returns `None` if the chain already has this requirement. If one comes
    /// back at a larger type, it would grow each time, so that is an error.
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
                // A type can't embed in a smaller one, so neither test below
                // could succeed.
                if earlier.size() > required_ty.size() {
                    continue;
                }
                if ty_embeds(earlier, required_ty) {
                    let name = self.symbols.spelling(member);
                    return Err(method_messages::endless_requirement(name).at(module, span));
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
            updates: self.work.pending_updates.len(),
            closings: self.work.pending_closings.len(),
            function_inputs: self.work.function_inputs.len(),
            join_inputs: self.work.pending_join_inputs.len(),
        }
    }

    /// Starts a component, which only settles its own requirements and those
    /// held for a top-level value.
    ///
    /// Whatever else earlier components left pending is a bound of a generic
    /// definition, and no later component can decide it.
    pub(super) fn begin_component(&mut self) {
        self.find_deciding_uses();
        let work = &mut self.work;
        let numerals = &work.pending_numerals;
        work.held_numerals
            .extend(work.component_numerals..numerals.len());
        work.held_numerals
            .retain(|&index| !numerals[index].resolved);
        work.component_numerals = numerals.len();
        work.component_methods = work.pending_methods.len();
    }

    pub(super) fn record_held_use(
        &mut self,
        value: Symbol,
        module: ModuleId,
        span: crate::ast::Span,
        ty: Ty,
    ) {
        if !self.work.held.contains(&value) {
            return;
        }
        let unknown: Vec<u32> = free_variables(self.env.infer.resolve(ty))
            .into_iter()
            .collect();
        if !unknown.is_empty() {
            let at = ModuleSite { module, span };
            self.work.held_uses.push(HeldUse { value, at, unknown });
        }
    }

    /// Finds the use that decided the type of each held value, if the component
    /// just checked did. That is the last use made while the type was unknown.
    fn find_deciding_uses(&mut self) {
        let uses = std::mem::take(&mut self.work.held_uses);
        for &value in &self.work.held {
            let Some(scheme) = self.env.values.get(&value) else {
                continue;
            };
            let unknown: Vec<u32> = free_variables(self.env.infer.resolve(scheme.ty))
                .into_iter()
                .collect();
            if !unknown.is_empty() {
                self.work.undecided.insert(value, unknown);
                continue;
            }
            let Some(before) = self.work.undecided.remove(&value) else {
                continue;
            };
            let shares = |used: &&HeldUse| {
                used.value == value || used.unknown.iter().any(|it| before.contains(it))
            };
            if let Some(used) = uses.iter().rev().find(shares) {
                self.work.checked.deciding_uses.insert(value, used.at);
            }
        }
    }

    /// Settles what has become pending since `marks`.
    ///
    /// If the code stored a function in a value, that error is reported first.
    /// A function that is stored and never called has undecided types of its
    /// own, and an error about those would be misleading.
    pub(super) fn finish_pending(
        &mut self,
        marks: Marks,
        finish: Finish<'_>,
    ) -> Result<(), PassError> {
        let finished = self.settle_pending(marks, finish);
        if self.survey.is_some() {
            self.settle_rest(marks, finish, finished);
            return Ok(());
        }
        self.stored_function(marks.function_inputs)?;
        finished
    }

    /// Rejects the first value since `function_inputs` that holds a function.
    ///
    /// The value can be a record, tuple, list or tag written with the function,
    /// or the result of a generic definition that was passed it. An expression
    /// whose own value is a function is left to specialization. Specialization
    /// also finds stored functions whose types are only known there.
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
            return Err(function_values::stored(&shown).at(inputs.module, inputs.span));
        }
        Ok(())
    }

    /// Settles for [`Self::finish_pending`], which checks for stored functions
    /// afterwards.
    pub(super) fn settle_pending(
        &mut self,
        marks: Marks,
        finish: Finish<'_>,
    ) -> Result<(), PassError> {
        let (pass, open) = match finish {
            Finish::Binding => (Pass::Waiting, HashSet::default()),
            Finish::Signed => (Pass::Choosing, HashSet::default()),
            Finish::Unsigned(types, names) => {
                (Pass::Choosing, self.generic_variables(types, names))
            }
        };
        if matches!(finish, Finish::Binding) {
            self.settle_known(marks, pass, &open)?;
            return self.finish_binding(marks);
        }
        self.settle_known(marks, pass, &open)?;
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
                .map_err(|message| message.at(closing.module, closing.span))?;
        }
        Ok(())
    }

    /// Settle what unification and the joins already decide.
    fn settle_known(
        &mut self,
        marks: Marks,
        pass: Pass,
        open: &HashSet<u32>,
    ) -> Result<(), PassError> {
        self.settle_by(marks, pass, open)?;
        // A branch whose type nothing decided gets the type of its join.
        if self.resolve_join_inputs(marks, super::joins::JoinResolution::Flush)? {
            self.settle_by(marks, pass, open)?;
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
        // In `x + 60 * 60`, `60 * 60` has the type of its result, which is also
        // the type of `x`. If a method's candidates have different shapes,
        // nothing is linked and its numeral is left for later.
        let mut numerals = HashSet::default();
        loop {
            let left = self.numerals_of_generic_results(marks, &generic);
            if left == numerals {
                break;
            }
            self.link_shapes(marks.methods, &left);
            numerals = left;
        }
        self.settle_by(marks, Pass::Choosing, &generic)?;
        Ok(generic)
    }

    fn default_numerals(
        &mut self,
        marks: Marks,
        mut generic: HashSet<u32>,
        held: &HashSet<u32>,
    ) -> Result<HashSet<u32>, PassError> {
        // Look for more generic types only if a numeral might take its default.
        // The argument of a method on a generic receiver can be generic too.
        if !generic.is_empty() && self.next_default(marks, &generic).is_some() {
            self.spread_generic(marks.methods, &mut generic);
        }
        // A numeral in a top-level value waits for the uses of that value
        // anywhere in the program.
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

    /// Keeps the methods from `start` on that wait for the type of a top-level
    /// value. They are settled after every definition is checked.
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

    /// Settles what waited for the top-level values, after every definition is
    /// checked. Each value then has the type that its uses agree on. A numeral
    /// that no use decides takes its default.
    pub(super) fn settle_held(&mut self) -> Result<(), PassError> {
        if self.work.held.is_empty() {
            return Ok(());
        }
        self.find_deciding_uses();
        let held_methods: HashSet<usize> = self.work.held_methods.iter().copied().collect();
        // A method that isn't held is a bound of a generic definition, so there
        // is nothing left to settle.
        for (index, pending) in self.work.pending_methods.iter_mut().enumerate() {
            if !held_methods.contains(&index) {
                pending.resolved = true;
            }
        }
        self.work.held.clear();
        self.work.held_methods.clear();
        self.work.held_numerals.clear();
        self.work.component_methods = 0;
        self.work.component_numerals = 0;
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

/// How many requirements on one chain may repeat an earlier one at other
/// unknown types.
///
/// The first repeat isn't an error, because later inference can still end the
/// chain. An endless chain reaches any limit, by Kruskal's tree theorem. Chains
/// branch, so the work is exponential in the limit, which is why it is small.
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

/// Returns whether `ty` is a function or contains one.
fn contains_function(ty: &Ty) -> bool {
    matches!(ty.view(), View::Function(..)) || ty.parts().iter().any(contains_function)
}

/// Returns where the argument at `at` is written. Index 0 is the receiver, for
/// which this returns `None`.
fn argument_at(pending: &PendingMethod, at: usize) -> Option<crate::ast::Span> {
    let places = pending.places.as_ref()?;
    places.arguments.get(at.checked_sub(1)?).copied()
}
