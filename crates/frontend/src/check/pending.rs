//! What inference holds until a type decides it: a method call until its
//! receiver is known, a word a declaration claims until its position's
//! type chooses the tag or the constructor, and a numeral until its type
//! is. Each is settled once unification has said what it can, at the end
//! of a binding, a clause, or a group of definitions inferred together.

use crate::literal::{IntegerLiteral, Notation, Sign};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::joins::is_never;
use super::unify::{Scheme, format_type_pair, free_variables, replaced, show, ty_embeds};
use super::{
    Bound, CallMismatch, Checker, Finish, Marks, MethodImpl, NumeralOperation, PendingMethod,
    PendingNumeral, PendingTag, Places, Reach, Reading, apply_signature, extra_arguments, failure,
    missing_arguments,
};
use super::{
    BoundMember, BoundSite, Defaulted, ExpressionSite, MethodCall, MethodName, ModuleSite,
    Requirement, SuppliedArguments, Ty, TypedSite, View,
};
use crate::blessed::{self, NumeralType};
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError, counted, given};
use crate::hir as h;
use crate::{ModuleId, Symbol};

/// A record a declared type holds in a constructor's fields.
struct ConstructorRecord {
    constructor: Symbol,
    /// Whether it is the record the type wraps.
    wraps: bool,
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
    /// The last: what is left is chosen, a bound, or refused.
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
        let Some(&ExpressionSite { site, span }) = pending.field_sites.get(at) else {
            return self.unify_at(pending.module, pending.span, field, expected_type);
        };
        let widened = self
            .infer
            .subsume(field, expected_type)
            .map_err(|reason| self.mismatch(pending.module, span, field, expected_type, &reason))?;
        if widened {
            self.widenings.push(TypedSite {
                site,
                ty: *expected_type,
            });
        }
        Ok(())
    }

    /// A value of any row holding `label` with these fields: open, so it
    /// flows to whatever handles more.
    pub(super) fn tag(&mut self, label: Symbol, fields: Vec<Ty>) -> Ty {
        Ty::variants(vec![(label, fields)], Some(self.infer.fresh()))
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
        let receiver = self.expr(module, receiver, locals)?;
        let mut argument_types = Vec::with_capacity(arguments.len());
        for argument in arguments {
            argument_types.push(self.expr(module, argument, locals)?);
        }
        Ok(self.defer_method(
            module,
            site,
            MethodCall {
                receiver,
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
            return Ok(());
        };
        for bound in bounds {
            let bound = bound.substituted(replacements);
            let View::Function(parameters, result) = bound.ty.view() else {
                continue;
            };
            let skipped = usize::from(!bound.associated);
            let required_ty = self.infer.resolve(Ty::function(
                std::iter::once(bound.owner)
                    .chain(parameters.iter().skip(skipped).copied())
                    .collect(),
                result,
            ));
            if self.is_recursive_requirement(
                bound.member,
                definition,
                &required_ty,
                ModuleSite { module, span },
            )? {
                continue;
            }
            self.pending_methods.push(PendingMethod {
                site: None,
                module,
                span,
                name: bound.member,
                receiver: bound.owner,
                arguments: parameters.iter().skip(skipped).copied().collect(),
                result,
                reach: if bound.associated {
                    Reach::Type
                } else if bound.bare {
                    Reach::Bare
                } else {
                    Reach::Called
                },
                resolved: false,
                required_by: Some(Requirement {
                    definition,
                    through: bound.through,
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

    /// Whether `definition`'s bound asking `member` at `asked` is owed
    /// already, by the pending method whose implementation owes it or one
    /// owing that: then it is met where that one is, as a call of itself
    /// is. One asked again at a larger type would owe another larger still
    /// each time it is met, and is refused.
    fn is_recursive_requirement(
        &self,
        member: Symbol,
        definition: Symbol,
        required_ty: &Ty,
        ModuleSite { module, span }: ModuleSite,
    ) -> Result<bool, PassError> {
        let mut parent_requirement = self.resolving_requirement;
        while let Some(index) = parent_requirement {
            let pending = &self.pending_methods[index];
            if pending.name == member
                && pending
                    .required_by
                    .is_some_and(|requirement| requirement.definition == definition)
            {
                let earlier = self.infer.resolve(Ty::function(
                    std::iter::once(pending.receiver)
                        .chain(pending.arguments.iter().copied())
                        .collect(),
                    pending.result,
                ));
                if earlier == *required_ty {
                    return Ok(true);
                }
                if ty_embeds(earlier, required_ty) {
                    let name = self.symbols.spelling(member);
                    return Err(failure(
                        module,
                        span,
                        format!("this asks for `{name}` through its bound again, at a larger type"),
                    )
                    .note("each time the bound is met it would owe another, without end")
                    .help("bound the method by types no larger than its own"));
                }
            }
            parent_requirement = pending.parent_requirement;
        }
        Ok(false)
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
    /// asks. A value it built that stores a function is refused first,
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

    /// The first expression since `function_inputs` handed a function that builds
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
            let message = format!("`{}` holds a function", show(resolved, self.symbols));
            return Err(PassError::at(inputs.module, inputs.span, message)
                .note("data may not store functions; a function is passed into a call"));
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
                    return Err(failure(
                        module,
                        span,
                        "a decimal numeral is a float, and no float is in the prelude",
                    ));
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
        Ok(())
    }

    /// Mark every method pending since `start` on a receiver not yet
    /// known as possibly typed by the default the numeral written at
    /// `written` is about to take, answering those marked. What the
    /// default and what it settles decide is its doing, so one the type
    /// then cannot meet says which numeral chose it; [`Self::unmark`]
    /// clears the mark on those it left undecided.
    fn mark_defaulted(&mut self, start: usize, written: ModuleSite, default: &Ty) -> Vec<usize> {
        let mut marked = Vec::new();
        for index in start..self.pending_methods.len() {
            let pending = &self.pending_methods[index];
            if !pending.resolved
                && pending.defaulted.is_none()
                && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_))
            {
                self.pending_methods[index].defaulted = Some(Defaulted {
                    written,
                    ty: *default,
                });
                marked.push(index);
            }
        }
        marked
    }

    /// Clear the mark [`Self::mark_defaulted`] left on those `marked`
    /// whose receiver the default did not decide.
    fn unmark(&mut self, marked: &[usize]) {
        for &index in marked {
            if matches!(
                self.infer
                    .resolve(self.pending_methods[index].receiver)
                    .view(),
                View::Var(_)
            ) {
                self.pending_methods[index].defaulted = None;
            }
        }
    }

    /// Whether a numeral a definition used here carries in at `receiver`
    /// is a decimal, owing its `of_decimal`: its default is a float.
    fn requires_decimal(&self, start: usize, receiver: &Ty) -> bool {
        let receiver = self.infer.resolve(receiver);
        self.pending_methods[start..].iter().any(|pending| {
            pending.numeral == Some(NumeralOperation::Decimal)
                && self.infer.resolve(pending.receiver) == receiver
        })
    }

    /// A numeral at the type its position gave it: a natural, what an
    /// integer's or a word's `from_nat` answers for it, or for a decimal a
    /// call of its float's `of_decimal`.
    fn elaborate(&mut self, numeral: &PendingNumeral) -> Result<(), PassError> {
        let ty = self.infer.resolve(numeral.ty);
        let float = match ty.view() {
            View::Named(name, []) => self.prelude.floats.iter().find(|float| float.ty == name),
            _ => None,
        };
        match (numeral.scale, float) {
            (Some(scale), Some(float)) => {
                if let Some(site) = numeral.site {
                    self.checked.literals.insert(
                        site,
                        blessed::decimal(numeral.magnitude.clone(), scale, numeral.sign, float),
                    );
                }
                return Ok(());
            }
            (Some(_), None) => {
                return Err(failure(
                    numeral.module,
                    numeral.span,
                    format!(
                        "a decimal numeral cannot be a `{}`: it is a float, an `F32` or an `F64`",
                        show(ty, self.symbols)
                    ),
                ));
            }
            (None, Some(float)) => {
                return Err(failure(
                    numeral.module,
                    numeral.span,
                    format!(
                        "a numeral with no point is not a float: write the `{}` with one, as `3.0`",
                        float.name
                    ),
                ));
            }
            (None, None) => {}
        }
        let kind = match ty.view() {
            View::Named(name, arguments) if name == self.prelude.nat && arguments.is_empty() => {
                NumeralType::Nat
            }
            View::Named(name, arguments) if name == self.prelude.int && arguments.is_empty() => {
                NumeralType::Int
            }
            View::Named(name, arguments)
                if arguments.is_empty()
                    && self.prelude.words.iter().any(|word| word.ty == name) =>
            {
                let word = self
                    .prelude
                    .words
                    .iter()
                    .find(|word| word.ty == name)
                    .expect("guarded");
                NumeralType::Word(word)
            }
            // Only the prelude's integers are numerals, and no conversion
            // is inserted to make one fit anything else.
            // A type that converts from a `Nat` is told so; one that does
            // not is told no conversion that is not there.
            _ => {
                let shown = show(ty, self.symbols);
                let message = format!("a numeral cannot be a `{shown}`");
                let error = failure(numeral.module, numeral.span, message)
                    .label(format!("expected `{shown}`, found a numeral"))
                    .note("a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`");
                let converts = matches!(ty.view(), View::Named(owner, _)
                    if self.symbols.find("of_nat").and_then(|of_nat| self.methods.get(&of_nat))
                        .is_some_and(|owned| owned.iter().any(|method| method.owner == owner)));
                return Err(if converts {
                    error.help(format!("make one from a `Nat` with `{shown}.of_nat`"))
                } else if is_never(&ty) {
                    error.note(
                        "nothing is a `[]`: a body of that type ends with a call that never answers, as `host.exit!(0)`",
                    )
                } else {
                    error
                });
            }
        };
        let elaboration_error = |error: blessed::LiteralElaborationError| {
            error.advise(failure(numeral.module, numeral.span, error.to_string()))
        };
        if numeral.notation == Notation::Character {
            blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(elaboration_error)?;
        }
        let value = blessed::numeral(
            IntegerLiteral {
                magnitude: numeral.magnitude.clone(),
                sign: numeral.sign,
                notation: numeral.notation,
            },
            kind,
            self.prelude,
        )
        .map_err(elaboration_error)?;
        // Whether the type takes the number waits on its `from_nat`, which
        // may be checked with this numeral: asked once all are.
        let conversion = match &value {
            blessed::LiteralExpr::Call(_, negated) => negated.first(),
            written => Some(written),
        };
        let owner = match kind {
            NumeralType::Nat => None,
            NumeralType::Int => Some(self.prelude.int),
            NumeralType::Word(word) => Some(word.ty),
        };
        if let (Some(ty), Some(conversion @ blessed::LiteralExpr::Narrowed { .. })) =
            (owner, conversion)
        {
            self.checked.narrowed.push(crate::typed::Written {
                module: numeral.module,
                span: numeral.span,
                ty,
                numeral: conversion.clone(),
            });
        }
        if let Some(site) = numeral.site {
            self.checked.literals.insert(site, value);
        }
        Ok(())
    }

    /// A binding settles what it can and leaves the rest to its definition,
    /// which may yet decide a numeral's type or a method's receiver.
    fn finish_binding(&mut self, marks: Marks) -> Result<(), PassError> {
        for index in marks.numerals..self.pending_numerals.len() {
            let numeral = self.pending_numerals[index].clone();
            if numeral.resolved || matches!(self.infer.resolve(numeral.ty).view(), View::Var(_)) {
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
        Ok(())
    }

    /// The variables of a component's types that generalizing it will
    /// quantify: those nothing outside it holds.
    fn generic_variables(&self, types: &[Ty], names: &HashSet<Symbol>) -> HashSet<u32> {
        let mut generic: HashSet<u32> = types
            .iter()
            .flat_map(|ty| free_variables(self.infer.resolve(ty)))
            .collect();
        let fixed = self.fixed(names);
        generic.retain(|variable| !fixed.contains(variable));
        generic
    }

    /// Where every method a generic receiver could have shares a shape --
    /// every `mul` is `T T -> T`, every `equals` answers a `Bool` -- that
    /// shape is context for the call before any default: in
    /// `double(x) -> x.mul(2)` the `2` is whatever `x` is.
    fn link_shapes(&mut self, start: usize, generic: &HashSet<u32>) {
        for index in start..self.pending_methods.len() {
            let pending = self.pending_methods[index].clone();
            if pending.resolved || pending.reach != Reach::Called {
                continue;
            }
            let View::Var(receiver) = self.infer.resolve(pending.receiver).view() else {
                continue;
            };
            if !generic.contains(&receiver) {
                continue;
            }
            let Some(implementations) = self.methods.get(&pending.name) else {
                continue;
            };
            let visible = &self.visible_methods[&pending.module];
            let shapes: Vec<_> = implementations
                .iter()
                .filter(|implementation| visible.contains(&implementation.target))
                .filter_map(|implementation| {
                    self.infer.probe(|trial| {
                        match trial.instantiate(&implementation.scheme).view() {
                            View::Function(parameters, result)
                                if parameters.len() == pending.arguments.len() + 1 =>
                            {
                                let receiver = trial.resolve(parameters[0]);
                                let shape = |ty: &Ty| {
                                    let ty = trial.resolve(ty);
                                    if ty == receiver {
                                        Some(None)
                                    } else if free_variables(ty).is_empty() {
                                        Some(Some(ty))
                                    } else {
                                        None
                                    }
                                };
                                Some((
                                    parameters[1..].iter().map(shape).collect::<Vec<_>>(),
                                    shape(&result),
                                ))
                            }
                            _ => None,
                        }
                    })
                })
                .collect();
            let Some((first_arguments, first_result)) = shapes.first().cloned() else {
                continue;
            };
            let shared = |position: &Option<Option<Ty>>, all: Vec<&Option<Option<Ty>>>| {
                position.is_some() && all.iter().all(|other| *other == position)
            };
            for (at, position) in first_arguments.iter().enumerate() {
                if shared(
                    position,
                    shapes.iter().map(|(arguments, _)| &arguments[at]).collect(),
                ) {
                    let linked = (*position).flatten().unwrap_or_else(|| Ty::var(receiver));
                    let _ = self.infer.unify(pending.arguments[at], linked);
                }
            }
            if shared(
                &first_result,
                shapes.iter().map(|(_, result)| result).collect(),
            ) {
                let linked = first_result.flatten().unwrap_or_else(|| Ty::var(receiver));
                let _ = self.infer.unify(pending.result, linked);
            }
        }
    }

    /// A numeral of a generic type is what that type's `from_nat` answers
    /// for the number written, negated through its `neg` where it is
    /// written so, at each specialization: the component owes both as
    /// bounds, and the numeral waits for its type. A decimal is built
    /// through its type's `of_decimal`.
    fn defer_numeral(&mut self, numeral: &PendingNumeral) -> Result<(), PassError> {
        let (builder, operation) = if numeral.scale.is_some() {
            ("of_decimal", NumeralOperation::Decimal)
        } else {
            ("from_nat", NumeralOperation::Natural)
        };
        let builder = self.method_symbol(numeral.module, numeral.span, builder)?;
        let nat = Ty::named(self.prelude.nat, Vec::new());
        // `from_nat` answers a `Result` of the type, refusing with whatever
        // the type refuses with.
        let (arguments, result) = if numeral.scale.is_some() {
            (vec![nat, nat], numeral.ty)
        } else {
            let error_ty = self.infer.fresh();
            let result = Ty::named(self.prelude.result, vec![numeral.ty, error_ty]);
            (vec![nat], result)
        };
        self.pending_methods.push(PendingMethod {
            site: None,
            module: numeral.module,
            span: numeral.span,
            name: builder,
            receiver: numeral.ty,
            arguments,
            result,
            reach: Reach::Type,
            resolved: false,
            required_by: None,
            parent_requirement: None,
            numeral: Some(operation),
            origin: None,
            defaulted: None,
            places: None,
            shown: None,
        });
        if numeral.sign.is_negative() {
            let neg = self.method_symbol(numeral.module, numeral.span, "neg")?;
            self.pending_methods.push(PendingMethod {
                site: None,
                module: numeral.module,
                span: numeral.span,
                name: neg,
                receiver: numeral.ty,
                arguments: Vec::new(),
                result: numeral.ty,
                reach: Reach::Called,
                resolved: false,
                required_by: None,
                parent_requirement: None,
                numeral: Some(NumeralOperation::Negation),
                origin: None,
                defaulted: None,
                places: None,
                shown: None,
            });
        }
        if let Some(site) = numeral.site {
            self.checked.deferred_numerals.insert(
                site,
                crate::typed::Numeral {
                    magnitude: numeral.magnitude.clone(),
                    sign: numeral.sign,
                    scale: numeral.scale,
                    notation: numeral.notation,
                },
            );
        }
        Ok(())
    }

    /// What stays open on a component's generic variables after it is
    /// checked: each becomes a bound its definitions carry, and a call
    /// written through one is recorded as a call through a bound. The same
    /// member on the same variable twice is one bound, at one type.
    pub(super) fn inferred_bounds(&mut self, marks: Marks) -> Result<Vec<Bound>, PassError> {
        let mut bounds: Vec<Bound> = Vec::new();
        for index in marks.methods..self.pending_methods.len() {
            let pending = self.pending_methods[index].clone();
            if pending.resolved {
                continue;
            }
            let owner = self.infer.resolve(pending.receiver);
            let mut parameters = pending.arguments.clone();
            if pending.reach != Reach::Type {
                parameters.insert(0, owner);
            }
            let ty = Ty::function(parameters, pending.result);
            match bounds.iter().position(|bound| {
                bound.member == pending.name
                    && bound.associated == (pending.reach == Reach::Type)
                    && bound.bare == (pending.reach == Reach::Bare)
                    && self.infer.resolve(bound.owner) == owner
            }) {
                Some(at) => {
                    bounds[at].numeral = bounds[at].numeral.or(pending.numeral);
                    let existing = bounds[at].ty;
                    self.unify_at(pending.module, pending.span, &ty, &existing)?;
                }
                None => bounds.push(Bound {
                    owner,
                    member: pending.name,
                    ty,
                    associated: pending.reach == Reach::Type,
                    bare: pending.reach == Reach::Bare,
                    through: None,
                    numeral: pending.numeral,
                    origin: pending.origin.or(Some(ModuleSite {
                        module: pending.module,
                        span: pending.span,
                    })),
                }),
            }
            if let Some(site) = pending.site {
                self.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner,
                        member: pending.name,
                    },
                });
            }
            self.pending_methods[index].resolved = true;
        }
        Ok(bounds)
    }

    /// Settle methods, claimed words and the ways into joins together
    /// until none moves: a method's answer can decide a word's position or
    /// a way's type, and a word's reading a method's receiver.
    pub(super) fn settle(&mut self, marks: Marks) -> Result<(), PassError> {
        self.settle_by(marks, Pass::Waiting, &HashSet::default())
    }

    /// The same, as far as `pass` goes with a receiver not yet known, the
    /// `generic` variables being those a bound may hold.
    fn settle_by(
        &mut self,
        marks: Marks,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        loop {
            self.settle_methods(marks.methods, pass, generic)?;
            let tags = self.settle_tags(marks.tags)?;
            let joins_changed =
                self.resolve_join_inputs(marks, super::joins::JoinResolution::Known)?;
            if !tags && !joins_changed {
                return Ok(());
            }
        }
    }

    /// Give every pending word whose position has a type its reading there:
    /// a tag row takes the tag, anything else a declared constructor.
    /// Answers whether any did.
    fn settle_tags(&mut self, start: usize) -> Result<bool, PassError> {
        let mut progress = self.settle_bare(TagResolution::Wait)?;
        for index in start..self.pending_tags.len() {
            if self.pending_tags[index].resolved {
                continue;
            }
            let pending = self.pending_tags[index].clone();
            match self.infer.resolve(pending.result).view() {
                View::Var(_) => continue,
                View::Variants(tags, _) => {
                    let fields = pending.fields.clone().unwrap_or_default();
                    // Where the row already holds the tag, each field flows
                    // into what the row says it holds.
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
                    self.unify_at(pending.module, pending.span, &row, &pending.result)?;
                    self.checked
                        .readings
                        .insert(pending.dual.site, Reading::Tag(pending.dual.spelling));
                }
                _ => self.settle_nominal(&pending)?,
            }
            self.pending_tags[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    /// Give each bare tag whose position has a type its reading there: a
    /// function's answer is the tag with the function's parameters as its
    /// fields, anything else the tag with none. Where nothing decided, and
    /// `default` says so, it is the tag with none.
    fn settle_bare(&mut self, resolution: TagResolution) -> Result<bool, PassError> {
        let mut progress = false;
        for index in 0..self.pending_bare.len() {
            let pending = self.pending_bare[index].clone();
            if pending.resolved {
                continue;
            }
            let expected_type = match self.infer.resolve(pending.ty).view() {
                View::Var(_) if resolution == TagResolution::Wait => continue,
                View::Function(parameters, _) => {
                    let row = self.tag(pending.label, parameters.to_vec());
                    Ty::function(parameters.to_vec(), row)
                }
                _ => self.tag(pending.label, Vec::new()),
            };
            // The position wants its type; the tag is what is there.
            self.unify_at(pending.module, pending.span, &expected_type, &pending.ty)?;
            self.pending_bare[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    /// Read a pending word as the declared constructor its position
    /// demands: its only claimant, or the one whose type the position has.
    fn settle_nominal(&mut self, pending: &PendingTag) -> Result<(), PassError> {
        let chosen = match pending.dual.candidates.as_slice() {
            [only] => *only,
            candidates => {
                let head = match self.infer.resolve(pending.result).view() {
                    View::Named(head, _) => Some(head),
                    View::Function(_, result) => match result.view() {
                        View::Named(head, _) => Some(head),
                        _ => None,
                    },
                    _ => None,
                };
                let Some(head) = head else {
                    return Err(self.ambiguous(pending));
                };
                *candidates
                    .iter()
                    .find(|candidate| self.constructor_owner(**candidate) == Some(head))
                    .ok_or_else(|| {
                        failure(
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
            let message = format!("the bare `{word}` reads as `{owner}.{word}` here");
            return Err(failure(pending.module, pending.span, message)
                .note(format!(
                    "inside `{owner}`'s block, a bare constructor is `{owner}`'s own"
                ))
                .help(format!("write `{other}.{word}` for `{other}`'s")));
        }
        let scheme = self.constructors.get(&chosen).cloned().ok_or_else(|| {
            failure(
                pending.module,
                pending.span,
                "constructor has no declared type",
            )
        })?;
        let ty = self.infer.instantiate(&scheme);
        // Where the position already has a type, that the constructor
        // builds another is the whole of what is wrong.
        let builds = |checker: &mut Self, built: &Ty| {
            let expected_type = checker.infer.resolve(pending.result);
            checker.infer.unify(pending.result, built).map_err(|_| {
                let (expected_type, built) =
                    format_type_pair(expected_type, checker.infer.resolve(built), checker.symbols);
                failure(pending.module, pending.span, "mismatched types")
                    .expected_found(expected_type, built.clone())
                    .note(format!(
                        "`{}` builds `{built}`",
                        checker.symbols.text(pending.dual.spelling)
                    ))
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
                    return Err(failure(
                        pending.module,
                        pending.span,
                        format!(
                            "constructor `{}` takes {}, but is given {}",
                            self.symbols.text(pending.dual.spelling),
                            counted(parameters.len(), "field"),
                            fields.len()
                        ),
                    ));
                }
                builds(self, &result)?;
                for (at, (field, parameter)) in fields.iter().zip(parameters.iter()).enumerate() {
                    self.field_flows(pending, at, field, parameter)?;
                }
            }
        }
        self.checked
            .readings
            .insert(pending.dual.site, Reading::Constructor(chosen));
        Ok(())
    }

    /// The type a declared constructor builds.
    fn constructor_owner(&self, constructor: Symbol) -> Option<Symbol> {
        let scheme = self.constructors.get(&constructor)?;
        let result = match scheme.ty.view() {
            View::Function(_, result) => result,
            _ => scheme.ty,
        };
        match result.view() {
            View::Named(owner, _) => Some(owner),
            _ => None,
        }
    }

    /// The one honest ambiguity: several types claim the word, and nothing
    /// says which type its position has.
    fn ambiguous(&self, pending: &PendingTag) -> PassError {
        let word = self.symbols.text(pending.dual.spelling);
        let readings: Vec<_> = pending
            .dual
            .candidates
            .iter()
            .filter_map(|candidate| self.constructor_owner(*candidate))
            .map(|owner| format!("`{}.{word}`", self.symbols.spelling(owner)))
            .collect();
        let message = format!("constructor `{word}` is ambiguous here");
        failure(pending.module, pending.span, message)
            .note(format!(
                "nothing decides between {}",
                readings.join(" and ")
            ))
            .help("qualify it, or let a signature decide")
    }

    /// Resolve pending methods. On the final pass one still ambiguous is an
    /// error, except on a receiver in `generic`, which becomes a bound.
    fn settle_methods(
        &mut self,
        start: usize,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        let final_pass = pass == Pass::Final;
        let mut generic = generic.clone();
        let mut unresolved: Vec<_> = (start..self.pending_methods.len())
            .filter(|index| !self.pending_methods[*index].resolved)
            .collect();
        loop {
            if pass != Pass::Waiting && self.may_spread(&unresolved, &generic) {
                self.spread_generic(start, &mut generic);
            }
            let mut progress = false;
            let mut next = Vec::new();
            let pushed = self.pending_methods.len();
            for index in unresolved {
                let pending = self.pending_methods[index].clone();
                let fields = self.field_candidates(&pending);
                if let [field] = fields.as_slice() {
                    self.apply_field(&pending, field)?;
                    self.pending_methods[index].resolved = true;
                    progress = true;
                    continue;
                }
                if fields.len() > 1 {
                    next.push(index);
                    continue;
                }
                match self.structural(&pending, pass)? {
                    Some(true) => {
                        self.pending_methods[index].resolved = true;
                        progress = true;
                        continue;
                    }
                    None => {
                        next.push(index);
                        continue;
                    }
                    Some(false) => {}
                }
                let owned = self.owned_methods(&pending);
                // A bare word with nothing handed it, on a receiver nothing
                // has said anything of yet, is a field of whatever it turns
                // out to be, as Ori reads `.name` without parentheses: it
                // waits for the receiver, and is no guess at a method.
                let may_be_field = pending.reach == Reach::Bare
                    && pending.arguments.is_empty()
                    && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_));
                // A receiver not yet known is taken for a type in scope
                // whose method fits only once its definition is done, as
                // what follows may make it a type not in scope with such a
                // method of its own, as `host.stdout` is; and a generic one
                // never is, owing the method as a bound.
                let unknown = matches!(self.infer.resolve(pending.receiver).view(), View::Var(_));
                let generic_receiver = matches!(
                    self.infer.resolve(pending.receiver).view(),
                    View::Var(variable) if generic.contains(&variable)
                );
                let waits = unknown && (pass == Pass::Waiting || generic_receiver);
                // The one method the receiver has is applied whether or not
                // it fits, which says why where it does not; on a receiver
                // not yet known, only once nothing else will say it, as the
                // call that answers it may have no such method itself.
                let candidates: Vec<_> = if may_be_field || waits {
                    Vec::new()
                } else if let [only] = owned.as_slice()
                    && (final_pass || !unknown)
                {
                    vec![only.clone()]
                } else {
                    owned
                        .iter()
                        .filter(|implementation| self.fits(&pending, implementation))
                        .cloned()
                        .collect()
                };
                match candidates.as_slice() {
                    // A field of a receiver nothing else says anything of is
                    // a field of whatever record it turns out to be, unless
                    // the receiver is generic: then it is a bound, met by
                    // any record or declared type having the field.
                    [] if pending.reach == Reach::Bare
                        && pending.arguments.is_empty()
                        && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_)) =>
                    {
                        if final_pass && !generic_receiver {
                            let projection = Self::projection(pending.name);
                            self.apply_field(&pending, &projection)?;
                            self.pending_methods[index].resolved = true;
                            progress = true;
                        } else {
                            next.push(index);
                        }
                    }
                    // A receiver not yet known may be one that has it, or a
                    // generic one owing it as a bound.
                    [] if match self.infer.resolve(pending.receiver).view() {
                        View::Var(variable) => !final_pass || generic.contains(&variable),
                        _ => false,
                    } =>
                    {
                        next.push(index);
                    }
                    // Said on the final pass, when what the call answers is
                    // known too, so the bound the refusal suggests is whole.
                    [] if !final_pass => next.push(index),
                    // A declared type's field that does not fit is still
                    // the field read, so what it answers is told against
                    // what is wanted rather than the field said missing.
                    [] if let Some(field) = self.declared_field(&pending) => {
                        self.apply_field(&pending, &field)?;
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    // A failed expectation's side whose type has no
                    // `to_str` is left unshown, its type named instead.
                    [] if let Some(root) = pending.shown => {
                        self.unshow(root, &pending);
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    [] => {
                        let name = self.symbols.text(pending.name);
                        let receiver = self.infer.resolve(pending.receiver);
                        let error = match receiver.view() {
                            View::Var(_) => {
                                let message = format!("no field or method `{name}` is in scope");
                                failure(pending.module, pending.span, message)
                            }
                            // A signature's variable has only what its bounds give.
                            View::Rigid(_) => self.unbounded(&pending),
                            _ if let Some(error) = self.unordered(&pending, &receiver) => error,
                            _ => self.lacking(&pending, &receiver),
                        };
                        return Err(error);
                    }
                    [candidate] => {
                        if let Some(error) = self.no_numeral(&pending) {
                            return Err(error);
                        }
                        self.resolving_requirement = Some(index);
                        let applied = self.apply_method(&pending, candidate);
                        self.resolving_requirement = None;
                        applied?;
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    _ => next.push(index),
                }
            }
            // What resolving these owes, and the calls a structural member
            // makes of its components, are asked in the next round.
            next.extend(pushed..self.pending_methods.len());
            if next.is_empty() {
                return Ok(());
            }
            if !progress {
                let waiting = next.iter().find(|index| {
                    !matches!(self.infer.resolve(self.pending_methods[**index].receiver).view(),
                        View::Var(variable) if generic.contains(&variable))
                });
                if final_pass && let Some(&index) = waiting {
                    let pending = self.pending_methods[index].clone();
                    if self.is_only_consumed(pending.receiver, &next) {
                        let empty = Ty::variants(Vec::new(), None);
                        self.unify_at(pending.module, pending.span, &pending.receiver, &empty)?;
                        unresolved = next;
                        continue;
                    }
                    let Some(root) = pending.shown else {
                        return Err(self.undecided(&pending));
                    };
                    self.unshow(root, &pending);
                    self.pending_methods[index].resolved = true;
                    next.retain(|&waiting| waiting != index);
                    unresolved = next;
                    continue;
                }
                return Ok(());
            }
            unresolved = next;
        }
    }

    /// The refusal of a numeral `pending` owes its type's `from_nat` for,
    /// where the type has one and still takes no numeral: only the
    /// prelude's integers do, whatever a type defines. Told where the type
    /// is handed, with the numeral it would have been.
    fn no_numeral(&self, pending: &PendingMethod) -> Option<PassError> {
        if pending.numeral != Some(NumeralOperation::Natural) {
            return None;
        }
        let receiver = self.infer.resolve(pending.receiver);
        let takes = match receiver.view() {
            View::Named(name, []) => {
                name == self.prelude.nat
                    || name == self.prelude.int
                    || self.prelude.words.iter().any(|word| word.ty == name)
            }
            View::Var(_) | View::Rigid(_) => true,
            _ => false,
        };
        if takes {
            return None;
        }
        let shown = show(receiver, self.symbols);
        let error = failure(
            pending.module,
            pending.span,
            format!("a numeral cannot be a `{shown}`"),
        )
        .note("a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`");
        Some(match pending.origin {
            Some(ModuleSite { module, span })
                if (module, span) != (pending.module, pending.span) =>
            {
                error.also(module, span, format!("this numeral would be a `{shown}`"))
            }
            _ => error,
        })
    }

    /// The refusal of `receiver`, a type known, lacking the member
    /// `pending` asks for. Where a numeral's default chose the type, it is
    /// told where the member is asked for, beside the numeral, rather than
    /// at the use that took the default, far from both.
    fn lacking(&self, pending: &PendingMethod, receiver: &Ty) -> PassError {
        let name = self.symbols.text(pending.name);
        let shown = show(receiver, self.symbols);
        let message = format!("`{shown}` has no field or method `{name}`");
        let error = match &pending.defaulted {
            Some(Defaulted {
                written: ModuleSite { module, span },
                ty: default,
            }) => {
                let ModuleSite {
                    module: at_module,
                    span: at_span,
                } = pending.origin.unwrap_or(ModuleSite {
                    module: pending.module,
                    span: pending.span,
                });
                let default = show(default, self.symbols);
                failure(at_module, at_span, message).also(
                    *module,
                    *span,
                    format!("nothing decides this numeral's type, so it is a `{default}`"),
                )
            }
            None => failure(pending.module, pending.span, message),
        };
        if let Some(help) = pending.site.and_then(|site| self.prefix_helps.get(&site)) {
            return error.help(*help);
        }
        if let Some(help) = self.derivable(pending.name, receiver) {
            return error.help(help);
        }
        let int = self.prelude.int;
        let int_has = self
            .methods
            .get(&pending.name)
            .is_some_and(|implementations| implementations.iter().any(|it| it.owner == int));
        if *receiver == Ty::named(self.prelude.nat, Vec::new()) && int_has {
            let help = if pending.defaulted.is_some() {
                "`Nat` has no negative numbers: use `Int` here, for example with a signature, or by writing `Int.of_nat(…)`"
            } else {
                "`Nat` has no negative numbers: use `Int` here, for example by writing `Int.of_nat(…)`"
            };
            return error.help(help);
        }
        error
    }

    /// Leave the failed expectation's side `root` shows unshown, as
    /// `pending`, which it is or owes, cannot be met: the receiver's type
    /// is named in its place.
    fn unshow(&mut self, root: usize, pending: &PendingMethod) {
        let site = self.pending_methods[root]
            .site
            .expect("a shown side is a written call");
        let receiver = show(self.infer.resolve(pending.receiver), self.symbols);
        self.checked.unshown.entry(site).or_insert(receiver);
    }

    /// How a declared type asks for `member`, where it is one the compiler
    /// derives from what the type holds: its signature, written with no
    /// body in the type's block, a `where` bound asking the same of each
    /// variable the type takes.
    fn derivable(&self, member: Symbol, receiver: &Ty) -> Option<String> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.data.get(&owner).or_else(|| self.earlier.get(&owner))?;
        let name = self.symbols.spelling(owner);
        let variables: Vec<_> = data
            .parameters
            .iter()
            .map(|parameter| self.symbols.text(*parameter))
            .collect();
        let ty = if variables.is_empty() {
            name.to_owned()
        } else {
            format!("{name}({})", variables.join(", "))
        };
        let is = |derived: Option<Symbol>| derived == Some(member);
        // A record has no order, so `cmp` is not derived from one: the
        // type writes its own.
        if is(self.prelude.cmp) && self.find_constructor_record(data).is_some() {
            return Some(format!(
                "`{name}` holds a record, which has no order: {}",
                self.write_cmp(data)
            ));
        }
        let (shape, bound): (String, fn(&str) -> String) = if is(self.prelude.equals) {
            (format!("({ty}, {ty}) -> Bool"), |a| {
                format!("Equatable({a})")
            })
        } else if is(self.prelude.cmp) {
            (format!("({ty}, {ty}) -> Order"), |a| {
                format!("Ordered({a})")
            })
        } else if is(self.prelude.to_str) {
            (format!("{ty} -> Str"), |a| format!("Printable({a})"))
        } else if is(self.prelude.hash_into) {
            (format!("({ty}, h) -> h"), |a| {
                format!("{a}.hash_into : ({a}, h) -> h")
            })
        } else {
            return None;
        };
        let mut bounds: Vec<_> = variables.iter().map(|variable| bound(variable)).collect();
        if is(self.prelude.hash_into) {
            bounds.insert(0, "Hasher(h)".to_owned());
        }
        let bounds = if bounds.is_empty() {
            String::new()
        } else {
            format!(" where {}", bounds.join(", "))
        };
        let member = self.symbols.text(member);
        Some(format!(
            "declare `{member} : {shape}{bounds}` with no body in `{name}`'s block to derive it"
        ))
    }

    /// A record asked for its `cmp`, which no record has, since nothing in
    /// `{name, age}` says which field comes first. Asked by a `cmp` a
    /// type derives, it is that type that cannot have one derived, and
    /// writes its own; asked elsewhere, the order is by a key.
    fn unordered(&self, pending: &PendingMethod, receiver: &Ty) -> Option<PassError> {
        let View::Record(fields, _) = receiver.view() else {
            return None;
        };
        if self.prelude.cmp != Some(pending.name) {
            return None;
        }
        let record = show(receiver, self.symbols);
        // A derived member's clauses are written at its signature, where
        // nothing else is.
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let deriving = self
            .methods
            .values()
            .flatten()
            .find(|method| self.defined.get(&method.target) == Some(&at))
            .and_then(|method| self.data.get(&method.owner));
        if let Some(data) = deriving {
            let message = format!(
                "`{}`'s `cmp` cannot be derived: it holds `{record}`, and a record has no order",
                self.symbols.spelling(data.name)
            );
            let help = self.write_cmp(data);
            return Some(failure(pending.module, pending.span, message).help(help));
        }
        let message = format!("`{record}` has no field or method `cmp`");
        let help = self.key(fields).map_or_else(
            || "a record has no order: wrap it in a type whose block writes `cmp`".to_owned(),
            |key| format!(
                "a record has no order: order by a key, as `sort_on(|r| {key})` does, or wrap it in a type whose block writes `cmp`"
            ),
        );
        Some(failure(pending.module, pending.span, message).help(help))
    }

    /// The names of a record's `fields`, in their order.
    fn named(&self, fields: &[(Symbol, Ty)]) -> Vec<Symbol> {
        let mut names: Vec<_> = fields.iter().map(|(name, _)| *name).collect();
        names.sort_by(|a, b| self.symbols.order(*a, *b));
        names
    }

    /// A key that orders records of `fields`: the first field, or a tuple
    /// of the first two, in the order of their names; none for `{}`.
    fn key(&self, fields: &[(Symbol, Ty)]) -> Option<String> {
        let names: Vec<_> = self
            .named(fields)
            .into_iter()
            .take(2)
            .map(|name| format!("r.{}", self.symbols.spelling(name)))
            .collect();
        match names.as_slice() {
            [] => None,
            [one] => Some(one.clone()),
            _ => Some(format!("({})", names.join(", "))),
        }
    }

    /// A record `data` holds as one of a constructor's fields.
    fn find_constructor_record(&self, data: &n::Data) -> Option<ConstructorRecord> {
        let wrapper = data
            .wrapper
            .iter()
            .map(|wrapper| (wrapper.constructor, true));
        let constructors = data
            .constructors
            .iter()
            .map(|constructor| (constructor.name, false));
        wrapper
            .chain(constructors)
            .find_map(|(constructor, wraps)| {
                let scheme = self.constructors.get(&constructor)?;
                let View::Function(fields, _) = scheme.ty.view() else {
                    return None;
                };
                fields.iter().find_map(|field| match field.view() {
                    View::Record(fields, None) => Some(ConstructorRecord {
                        constructor,
                        wraps,
                        first: self.named(fields).first().copied(),
                    }),
                    _ => None,
                })
            })
    }

    /// How a type holding a record has a `cmp`: it writes one, ordering
    /// by the fields its domain orders by, as a wrapper's example shows.
    fn write_cmp(&self, data: &n::Data) -> String {
        let name = self.symbols.spelling(data.name);
        let example = self.find_constructor_record(data).and_then(|record| {
            let field = self.symbols.spelling(record.first?);
            let constructor = self.symbols.spelling(record.constructor);
            record.wraps.then(|| {
                format!(
                    ", as `cmp({constructor}(a), {constructor}(b)) -> a.{field}.cmp(b.{field})`"
                )
            })
        });
        format!(
            "write `cmp`'s clauses in `{name}`'s block{}",
            example.unwrap_or_default()
        )
    }

    /// Whether every member still waiting on `receiver`, a type nothing
    /// decides, only reads a value of it: `equals` or `to_str`. Such a type
    /// defaults to `[]`, which has both. Nothing builds its values, so no
    /// call of them runs and the choice cannot change what the program does.
    fn is_only_consumed(&self, receiver: Ty, waiting: &[usize]) -> bool {
        let receiver = self.infer.resolve(receiver);
        if !matches!(receiver.view(), View::Var(_)) {
            return false;
        }
        let consumers = [self.prelude.equals, self.prelude.to_str];
        waiting
            .iter()
            .map(|&index| &self.pending_methods[index])
            .filter(|pending| self.infer.resolve(pending.receiver) == receiver)
            .all(|pending| pending.numeral.is_none() && consumers.contains(&Some(pending.name)))
    }

    /// A member asked of a value whose type nothing decides, where more
    /// than one type has it. Where another member's bound asks it, the
    /// value whose member was called is quoted, with the part left open.
    fn undecided(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let message = format!("`{member}` is asked where nothing decides a type it needs");
        let mut origin = pending;
        while let Some(index) = origin.parent_requirement {
            origin = &self.pending_methods[index];
        }
        let note = if std::ptr::eq(origin, pending) {
            format!("more than one type has `{member}`, and nothing here says which this value is")
        } else {
            let receiver = show(self.infer.resolve(origin.receiver), self.symbols);
            let owner = self.symbols.text(origin.name);
            format!(
                "`{receiver}`'s `{owner}` asks the `{member}` of its `_`, and nothing here says what that is"
            )
        };
        failure(pending.module, pending.span, message)
            .note(note)
            .help("let a signature decide it")
    }

    /// Why a signed body's own variable has no `pending`: its signature
    /// gives it none. Where a definition used here asks it, that says so,
    /// and the alias it asks through is what to write.
    fn unbounded(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let receiver = self.infer.resolve(pending.receiver);
        let variable = self
            .current_names
            .iter()
            .find(|(_, ty)| self.infer.resolve(*ty) == receiver)
            .map(|(name, _)| self.symbols.text(*name));
        let message = variable.map_or_else(
            || format!("a type variable has no field or method `{member}`"),
            |variable| format!("the type variable `{variable}` has no field or method `{member}`"),
        );
        // A numeral asks its member of the type without writing it, so the
        // refusal says the numeral is why, and the bound whole.
        if let (Some(operation), None) = (pending.numeral, pending.required_by) {
            let named = variable.unwrap_or("a");
            let (what, needs, bound) = match operation {
                NumeralOperation::Natural => (
                    "a numeral",
                    "this numeral needs",
                    format!("{named}.from_nat : Nat -> Result({named}, e)"),
                ),
                NumeralOperation::Decimal => (
                    "a decimal",
                    "this decimal needs",
                    format!("{named}.of_decimal : (Nat, Nat) -> {named}"),
                ),
                NumeralOperation::Negation => (
                    "a negative numeral",
                    "negating this numeral needs",
                    format!("{named}.neg : {named} -> {named}"),
                ),
            };
            let message = variable.map_or_else(
                || format!("this type variable cannot take {what}"),
                |variable| format!("the type variable `{variable}` cannot take {what}"),
            );
            return failure(pending.module, pending.span, message)
                .label(format!("{needs} `{named}.{member}`"))
                .help(format!("add `{bound}` to the signature's `where`"));
        }
        let error = failure(pending.module, pending.span, message);
        let written = variable.and_then(|variable| self.written_bound(pending, variable));
        let help = written.map_or_else(
            || format!("give it `{member}` with a `where` bound in the signature"),
            |bound| format!("write `{bound}` in the signature's `where`"),
        );
        let Some(Requirement {
            definition,
            through,
        }) = pending.required_by
        else {
            return error.help(help);
        };
        let definition = self.symbols.spelling(definition);
        let error = error.note(format!("`{definition}`, used here, asks for `{member}`"));
        match (through, variable) {
            (Some(alias), Some(variable)) => error.help(format!(
                "write `{}({variable})` in the signature's `where`, as `{definition}` does",
                self.symbols.spelling(alias)
            )),
            _ => error.help(help),
        }
    }

    /// The bound that would give `variable` what `pending` calls on it, as
    /// a signature writes it, where every type in it is known.
    fn written_bound(&self, pending: &PendingMethod, variable: &str) -> Option<String> {
        if pending.reach != Reach::Called {
            return None;
        }
        let names: HashMap<u32, Symbol> = self
            .current_names
            .iter()
            .filter_map(|(name, ty)| match self.infer.resolve(ty).view() {
                View::Rigid(variable) => Some((variable, *name)),
                _ => None,
            })
            .collect();
        let parameters: Vec<Ty> = std::iter::once(&pending.receiver)
            .chain(&pending.arguments)
            .map(|ty| self.infer.resolve(ty))
            .collect();
        let ty = Ty::function(parameters, self.infer.resolve(pending.result));
        let known = replaced(ty, &|leaf| match leaf.view() {
            View::Rigid(variable) => names
                .get(&variable)
                .map(|name| Ty::named(*name, Vec::new())),
            _ => None,
        });
        let shown = show(known, self.symbols);
        let member = self.symbols.text(pending.name);
        (!shown.contains(['_', '\''])).then(|| format!("{variable}.{member} : {shown}"))
    }

    fn field_candidates(&mut self, pending: &PendingMethod) -> Vec<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return Vec::new();
        }
        let receiver = self.infer.resolve(pending.receiver);
        // A closed record without the field has none, and is refused as
        // having no such member.
        if let View::Record(fields, tail) = receiver.view() {
            let has = tail.is_some() || fields.iter().any(|(name, _)| *name == pending.name);
            return if has {
                vec![Self::projection(pending.name)]
            } else {
                Vec::new()
            };
        }
        let Some(fields) = self.fields.get(&pending.name) else {
            return Vec::new();
        };
        // A receiver not yet known waits to be known, and is at the last
        // a record having the field: which declared types have a field of
        // that name says nothing of it, and one declared anywhere would
        // otherwise change what an unrelated projection means.
        let View::Named(owner, _) = receiver.view() else {
            return Vec::new();
        };
        fields
            .iter()
            .filter(|field| field.owner == owner)
            .filter(|field| {
                self.infer.probe(|trial| {
                    apply_signature(trial, pending, &field.scheme, self.symbols).is_ok()
                })
            })
            .map(|field| field.scheme.clone())
            .collect()
    }

    /// The field `pending` reads off a declared type having one of that
    /// name, whether or not it fits.
    fn declared_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return None;
        }
        let View::Named(owner, _) = self.infer.resolve(pending.receiver).view() else {
            return None;
        };
        let fields = self.fields.get(&pending.name)?;
        let field = fields.iter().find(|field| field.owner == owner)?;
        Some(field.scheme.clone())
    }

    /// Whether spreading `generic` could say anything of these: only a
    /// receiver not yet known, and not yet held generic, asks it. Each
    /// spread walks every pending method, and a pass may go round once
    /// for each it resolves.
    fn may_spread(&self, unresolved: &[usize], generic: &HashSet<u32>) -> bool {
        !generic.is_empty()
            && unresolved.iter().any(|&index| {
                matches!(
                    self.infer.resolve(self.pending_methods[index].receiver).view(),
                    View::Var(variable) if !generic.contains(&variable)
                )
            })
    }

    /// Add to `generic` what a member of a receiver holding a generic
    /// variable reads and answers: a field read off a generic record, or
    /// what a generic value's member takes and answers, is as generic as
    /// the value, and a bound on it will say so. Until nothing more joins.
    fn spread_generic(&self, start: usize, generic: &mut HashSet<u32>) {
        loop {
            let before = generic.len();
            // A generic variable since bound to a record holds what the
            // record does.
            let bound: Vec<u32> = generic
                .iter()
                .flat_map(|&variable| free_variables(self.infer.resolve(Ty::var(variable))))
                .collect();
            generic.extend(bound);
            for pending in &self.pending_methods[start..] {
                let receiver = free_variables(self.infer.resolve(pending.receiver));
                if receiver.iter().any(|variable| generic.contains(variable)) {
                    generic.extend(receiver);
                    for ty in pending.arguments.iter().chain([&pending.result]) {
                        generic.extend(free_variables(self.infer.resolve(ty)));
                    }
                }
            }
            if generic.len() == before {
                return;
            }
        }
    }

    /// Reading field `name` of a record: `{name: t, *} -> t`, which reads it
    /// from a record that has it and asks it of one that is open. Its two
    /// variables are the scheme's own, never linked, since a scheme is
    /// instantiated before it is used.
    fn projection(name: Symbol) -> Scheme {
        let (field, rest) = (u32::MAX, u32::MAX - 1);
        Scheme {
            variables: vec![field, rest],
            ty: Ty::function(
                vec![Ty::record(
                    vec![(name, Ty::var(field))],
                    Some(Ty::var(rest)),
                )],
                Ty::var(field),
            ),
        }
    }

    /// `equals` and `to_str` on a closed record, a tuple or a tag row, `cmp`
    /// on a tuple, and `hash_into` on a record or a tuple, which such values have with no
    /// declaration: each asks the same of every component, position by
    /// position for a tuple and field by field of each tag for a row. A
    /// record and a row have no `cmp`, having no order of their fields or
    /// tags, and an open record has neither, its other fields being a
    /// caller's, as a row a caller may add tags to has neither `equals` nor
    /// `to_str`. Answers whether `pending` was one, or nothing while a record
    /// or row may yet be closed.
    fn structural(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Option<bool>, PassError> {
        let receiver = self.infer.resolve(pending.receiver);
        let components = match receiver.view() {
            View::Tuple(members) => members.to_vec(),
            View::Record(fields, _) => fields.iter().map(|(_, ty)| *ty).collect(),
            View::Variants(tags, _) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .collect(),
            _ => return Ok(Some(false)),
        };
        // Which of the members a structural type has is asked, by the
        // symbols the prelude resolved; the spelling is only for messages.
        let is = |member: Option<Symbol>| member == Some(pending.name);
        let spelled = self.symbols.text(pending.name);
        // `hash_into` feeds each component to a hasher and answers it fed:
        // what it answers is whatever hasher it was handed.
        let hashing = is(self.prelude.hash_into)
            && matches!(receiver.view(), View::Tuple(_) | View::Record(..))
            && pending.arguments.len() == 1;
        let return_ty = if is(self.prelude.equals) {
            Ty::named(self.prelude.bool_, Vec::new())
        } else if is(self.prelude.cmp) && matches!(receiver.view(), View::Tuple(_)) {
            Ty::named(self.prelude.order, Vec::new())
        } else if is(self.prelude.to_str) {
            Ty::named(self.prelude.str_, Vec::new())
        } else if hashing {
            pending.arguments[0]
        } else {
            return Ok(Some(false));
        };
        if let View::Record(_, Some(tail)) = receiver.view() {
            if pass != Pass::Final && matches!(tail.view(), View::Var(_)) {
                return Ok(None);
            }
            return Err(failure(
                pending.module,
                pending.span,
                format!(
                    "a record with `*` has no `{spelled}`: the `*` stands for fields the caller chooses"
                ),
            ));
        }
        // A row's rest nothing else fills closes to nothing, but may be
        // filled yet until checking is done.
        if let View::Variants(_, Some(tail)) = receiver.view() {
            match tail.view() {
                View::Var(_) if pass != Pass::Final => return Ok(None),
                View::Var(_) => {}
                _ => {
                    return Err(failure(
                        pending.module,
                        pending.span,
                        format!(
                            "`{}` has no `{spelled}`: its `*` stands for tags the caller chooses",
                            show(receiver, self.symbols)
                        ),
                    ));
                }
            }
        }
        // `to_str` takes the value alone, `hash_into` a hasher, and the
        // others a second like it.
        let unary = is(self.prelude.to_str);
        match pending.arguments.as_slice() {
            [] if unary => {}
            [_] if hashing => {}
            [other] if !unary => self.unify_at(pending.module, pending.span, other, &receiver)?,
            _ => return Ok(Some(false)),
        }
        self.unify_at(pending.module, pending.span, &return_ty, &pending.result)?;
        for component in &components {
            let arguments = if unary {
                Vec::new()
            } else if hashing {
                vec![return_ty]
            } else {
                vec![*component]
            };
            self.pending_methods.push(PendingMethod {
                site: None,
                module: pending.module,
                span: pending.span,
                name: pending.name,
                receiver: *component,
                arguments,
                result: return_ty,
                reach: Reach::Called,
                resolved: false,
                required_by: None,
                parent_requirement: None,
                numeral: None,
                origin: pending.origin,
                defaulted: pending.defaulted,
                places: None,
                shown: pending.shown,
            });
        }
        if let Some(site) = pending.site {
            self.checked.methods.insert(site, pending.name);
        }
        Ok(Some(true))
    }

    /// The visible methods named at `pending` that its receiver could have.
    fn owned_methods(&self, pending: &PendingMethod) -> Vec<MethodImpl> {
        let implementations = self
            .methods
            .get(&pending.name)
            .map_or(&[][..], Vec::as_slice);
        let receiver = self.infer.resolve(pending.receiver);
        // A rigid receiver is a signed body's own variable: what it has is
        // what its bounds say. One not yet known may be such a variable too,
        // so a bound is as much a candidate for it as a declared method.
        let bounded = self
            .current
            .iter()
            .filter(|bound| {
                bound.member == pending.name
                    && bound.associated == (pending.reach == Reach::Type)
                    && match receiver.view() {
                        View::Rigid(_) => self.infer.resolve(bound.owner) == receiver,
                        View::Var(_) => true,
                        _ => false,
                    }
            })
            .map(|bound| MethodImpl {
                owner: pending.name,
                target: pending.name,
                scheme: Scheme {
                    variables: Vec::new(),
                    ty: bound.ty,
                },
                bound: true,
            });
        if let View::Rigid(_) = receiver.view() {
            return bounded.collect();
        }
        // A value's own type's methods are its, wherever the value went and
        // whether or not its type was imported; one not yet known may have
        // only those in scope, which are what inference chooses among.
        let visible = &self.visible_methods[&pending.module];
        implementations
            .iter()
            .filter(|implementation| match receiver.view() {
                View::Named(owner, _) => implementation.owner == owner,
                View::Var(_) => visible.contains(&implementation.target),
                _ => false,
            })
            .cloned()
            .chain(bounded)
            .collect()
    }

    /// Whether `implementation` takes the arguments given at `pending`.
    fn fits(&mut self, pending: &PendingMethod, implementation: &MethodImpl) -> bool {
        let symbols = self.symbols;
        self.infer
            .probe(|trial| apply_signature(trial, pending, &implementation.scheme, symbols).is_ok())
    }

    fn apply_field(&mut self, pending: &PendingMethod, scheme: &Scheme) -> Result<(), PassError> {
        apply_signature(&mut self.infer, pending, scheme, self.symbols)
            .map_err(|misfit| self.misfit(pending, misfit, None))?;
        // A bound a use owes, met by a field, names nothing where it stands.
        if let Some(site) = pending.site {
            self.checked.projections.insert(site, pending.name);
        }
        Ok(())
    }

    /// Why `pending` does not fit the member it reaches, `target` where that
    /// is a definition. An argument that does not fit is pointed at where it
    /// is written, as Rust does, with the method whose arguments are
    /// incorrect, or for an operator, the operand whose type it wanted.
    fn misfit(
        &self,
        pending: &PendingMethod,
        misfit: CallMismatch,
        target: Option<Symbol>,
    ) -> PassError {
        let module = pending.module;
        let (at, expected_type, given) = match misfit {
            CallMismatch::Message(message) => return failure(module, pending.span, message),
            CallMismatch::Argument {
                at,
                expected_type,
                given,
                callback,
            } => match callback.zip(argument_at(pending, at)) {
                Some((counts, argument)) => {
                    return super::miscounted_callback(module, argument, counts);
                }
                None => (at, expected_type, given),
            },
            CallMismatch::Count {
                parameter_count,
                missing,
                extra,
            } => return self.miscounted_method(pending, parameter_count, &missing, &extra),
        };
        let written = pending.places.as_ref().and_then(|places| {
            let argument = *places.arguments.get(at.checked_sub(1)?)?;
            Some((places, argument))
        });
        let Some((places, argument)) = written else {
            let which = if at == 0 {
                "the receiver".to_owned()
            } else {
                format!("argument {at}")
            };
            let name = self.symbols.text(pending.name);
            return failure(
                module,
                pending.span,
                format!("{which} of `{name}` should be `{expected_type}`, but is `{given}`"),
            );
        };
        let error = failure(module, argument, "mismatched types")
            .expected_found(expected_type.clone(), given);
        let Some(member) = places.member else {
            let receiver = show(self.infer.resolve(pending.receiver), self.symbols);
            return if receiver == expected_type {
                error.also(
                    module,
                    places.receiver,
                    format!("expected because this is `{expected_type}`"),
                )
            } else {
                error
            };
        };
        let error = error.also(module, member, "arguments to this method are incorrect");
        match target.and_then(|target| self.defined.get(&target)) {
            Some(&ModuleSite { module, span }) => error.also(module, span, "method defined here"),
            None => error,
        }
    }

    /// A method call handed more or fewer arguments than its method takes,
    /// `taken`: pointed at as rustc does, at the method's name, with the
    /// argument list that misses some or each argument too many.
    fn miscounted_method(
        &self,
        pending: &PendingMethod,
        parameter_count: usize,
        missing: &[String],
        extra: &[String],
    ) -> PassError {
        let module = pending.module;
        let name = self.symbols.text(pending.name);
        let message = format!(
            "`{name}` takes {}, but {} given",
            counted(parameter_count, "argument"),
            given(pending.arguments.len())
        );
        let written = pending
            .places
            .as_ref()
            .and_then(|places| Some((places, places.member?)));
        let Some((places, member)) = written else {
            let error = failure(module, pending.span, message);
            if missing.is_empty() {
                return error.help(if extra.len() == 1 {
                    "remove the extra argument"
                } else {
                    "remove the extra arguments"
                });
            }
            let supplied = SuppliedArguments {
                name,
                argument_count: pending.arguments.len(),
            };
            return missing_arguments(error, module, None, supplied, missing);
        };
        let error = failure(module, member, message);
        if missing.is_empty() {
            let extra: Vec<_> = places.arguments[parameter_count..]
                .iter()
                .copied()
                .zip(extra.iter().cloned())
                .collect();
            return extra_arguments(error, module, &extra);
        }
        let parenthesized = crate::ast::Span {
            start: member.end,
            end: pending.span.end,
        };
        let supplied = SuppliedArguments {
            name,
            argument_count: pending.arguments.len(),
        };
        missing_arguments(error, module, Some(parenthesized), supplied, missing)
    }

    fn apply_method(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> Result<(), PassError> {
        let replacements = apply_signature(
            &mut self.infer,
            pending,
            &implementation.scheme,
            self.symbols,
        )
        .map_err(|misfit| self.misfit(pending, misfit, Some(implementation.target)))?;
        // An obligation names nothing where it stands; a call through a
        // bound names its implementation only once it is specialized; a call
        // of an implementation owes that implementation's own bounds.
        if implementation.bound {
            if let Some(site) = pending.site {
                self.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner: pending.receiver,
                        member: pending.name,
                    },
                });
            }
        } else {
            if let Some(site) = pending.site {
                self.checked.methods.insert(site, implementation.target);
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

/// Whether an inferred type holds a function anywhere, itself included.
fn contains_function(ty: &Ty) -> bool {
    matches!(ty.view(), View::Function(..)) || ty.parts().iter().any(contains_function)
}

/// Where the argument at `at`, the receiver first, is written.
fn argument_at(pending: &PendingMethod, at: usize) -> Option<crate::ast::Span> {
    let places = pending.places.as_ref()?;
    places.arguments.get(at.checked_sub(1)?).copied()
}
