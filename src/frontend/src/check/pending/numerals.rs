use super::{
    Checker, Defaulted, HashSet, IntegerLiteral, Marks, ModuleSite, Notation, NumeralOperation,
    NumeralType, PassError, PendingMethod, PendingNumeral, Reach, Symbol, Ty, View, blessed,
    free_variables, is_never, show,
};
use crate::check::{Cause, Mismatch, TypedSpan};
use crate::warnings::VisibleOwner;
use faun_diagnostics::numerals::{self, Literal};
use faun_diagnostics::returns;
use faun_diagnostics::types::{self, Alike};

/// The character that `numeral` stands for, if a string can contain it without
/// an escape.
fn plain_character(numeral: &PendingNumeral) -> Option<char> {
    let scalar = u32::try_from(&numeral.magnitude).ok()?;
    let character = char::from_u32(scalar)?;
    let is_plain = character == ' ' || character.is_ascii_graphic();
    (is_plain && !matches!(character, '"' | '\\' | '$')).then_some(character)
}

const fn literal(notation: Notation) -> Literal {
    match notation {
        Notation::Character => Literal::Character,
        Notation::Numeric => Literal::Numeral,
    }
}

fn without_point(numeral: &PendingNumeral, float: &str) -> PassError {
    let error = match numeral.notation {
        Notation::Character => numerals::cannot_be(Literal::Character, float),
        Notation::Numeric => {
            let sign = if numeral.sign.is_negative() { "-" } else { "" };
            numerals::needs_point(&format!("{sign}{}", numeral.magnitude), float)
        }
    };
    error.at(numeral.module, numeral.span)
}

impl Checker<'_> {
    /// Marks each method whose receiver is still unknown, because this
    /// numeral's default type may decide it. If the method then fails, the
    /// error can show the numeral.
    pub(in crate::check) fn mark_defaulted(
        &mut self,
        start: usize,
        written: ModuleSite,
        default: &Ty,
    ) -> Vec<usize> {
        let mut marked = Vec::new();
        for index in start..self.work.pending_methods.len() {
            let pending = &self.work.pending_methods[index];
            if !pending.resolved
                && pending.defaulted.is_none()
                && matches!(
                    self.env.infer.resolve(pending.receiver).view(),
                    View::Var(_)
                )
            {
                self.work.pending_methods[index].defaulted = Some(Defaulted {
                    written,
                    ty: *default,
                });
                marked.push(index);
            }
        }
        marked
    }

    /// Clears the marks of methods whose receiver the default didn't decide.
    pub(in crate::check) fn unmark(&mut self, marked: &[usize]) {
        for &index in marked {
            if matches!(
                self.env
                    .infer
                    .resolve(self.work.pending_methods[index].receiver)
                    .view(),
                View::Var(_)
            ) {
                self.work.pending_methods[index].defaulted = None;
            }
        }
    }

    /// Returns whether a decimal numeral has the type of `receiver`, which then
    /// defaults to a float.
    pub(in crate::check) fn requires_decimal(&self, start: usize, receiver: &Ty) -> bool {
        let receiver = self.env.infer.resolve(receiver);
        self.work.pending_methods[start..].iter().any(|pending| {
            pending.numeral == Some(NumeralOperation::Decimal)
                && self.env.infer.resolve(pending.receiver) == receiver
        })
    }

    /// The error for a decimal that must be an integer because of the operand
    /// beside it, as in `1 + 1.5` or `n * 1.5`. If that operand is a numeral,
    /// the error is that it lacks a decimal point.
    pub(in crate::check) fn point_left_out(
        &self,
        ModuleSite { module, span }: ModuleSite,
        expected: Option<Ty>,
    ) -> Option<PassError> {
        let is_integer = |ty: Ty| {
            let ty = self.env.infer.resolve(ty);
            !matches!(ty.view(), View::Var(_) | View::Rigid(_)) && self.takes_integer_numeral(ty)
        };
        let numerals = || {
            let numerals = self.work.pending_numerals.iter();
            numerals.filter(|numeral| numeral.module == module && is_integer(numeral.ty))
        };
        let decimal = numerals().find(|numeral| {
            numeral.scale.is_some()
                && span.start <= numeral.span.start
                && numeral.span.end <= span.end
        })?;
        let at = ModuleSite {
            module,
            span: decimal.span,
        };
        let other = match self.work.causes.get(&at) {
            Some(Cause::Equal(_, other)) => *other,
            _ => self.right_operand(at)?,
        };
        let floats = &self.prelude.floats;
        let needed = floats
            .iter()
            .find(|float| expected == Some(Ty::named(float.ty, Vec::new())));
        let integer =
            numerals().find(|numeral| numeral.scale.is_none() && numeral.span == other.span);
        match integer {
            Some(integer) => {
                let float = needed.or_else(|| floats.first())?;
                Some(without_point(integer, &float.name))
            }
            None if is_integer(other.ty) => {
                let float = Ty::named(needed?.ty, Vec::new());
                Some(self.integer_beside_decimal(other, at, float))
            }
            None => None,
        }
    }

    /// The right operand of the operator whose left operand is at `left`.
    fn right_operand(&self, left: ModuleSite) -> Option<TypedSpan> {
        self.work.pending_methods.iter().find_map(|pending| {
            let places = pending.places.as_ref()?;
            let written = ModuleSite {
                module: pending.module,
                span: places.receiver,
            };
            (places.same_operands && written == left).then(|| TypedSpan {
                span: places.arguments[0],
                ty: pending.arguments[0],
            })
        })
    }

    /// The error for an operator with an integer on one side and a decimal on
    /// the other. `float` is the type that the decimal needs.
    fn integer_beside_decimal(
        &self,
        integer: TypedSpan,
        decimal: ModuleSite,
        float: Ty,
    ) -> PassError {
        let reason = Mismatch::Conflict(types::Conflict::Incompatible);
        let error = self.mismatch(decimal.module, integer.span, &integer.ty, &float, &reason);
        let error = types::between(error, Alike::Operands);
        types::because_of_value(error, decimal, Some(&show(float, &self.names)))
    }

    /// The error for a numeral whose type isn't a number's. A name or a generic
    /// function may carry the numeral to the use that needs this type. The
    /// error then marks that use.
    fn misplaced_numeral(&self, numeral: &PendingNumeral, ty: Ty) -> PassError {
        let shown = show(ty, &self.names);
        let at = ModuleSite {
            module: numeral.module,
            span: numeral.span,
        };
        if let Some(used) = self.carried(at, ty) {
            let error = numerals::carried_mismatch(&shown).at(at.module, used);
            let at = ModuleSite { span: used, ..at };
            let error = self.explain_recorded(error, at, Some(ty));
            return self.interpolation_text(error, ty);
        }
        if self.success(ty).is_some()
            && let Some(&Cause::Equal(Alike::Operands, operand)) = self.work.causes.get(&at)
        {
            return types::result_as_operand(&shown)
                .at(at.module, operand.span)
                .rewritten(self.value_or_fallback().of(operand.span));
        }
        numerals::mismatch(literal(numeral.notation), &shown).at(numeral.module, numeral.span)
    }

    /// The error for a numeral used as text. It suggests a string if the
    /// numeral can be written as one.
    fn numeral_as_text(&self, numeral: &PendingNumeral, ty: Ty) -> PassError {
        if let Some(sum) = self.sum_of(ty) {
            return self.lacking(sum, &ty);
        }
        let error = self.misplaced_numeral(numeral, ty);
        if error.at.span != numeral.span {
            return error;
        }
        let at = error.at;
        let error = self.explain_recorded(error, at, Some(ty));
        match numeral.notation {
            Notation::Character => match plain_character(numeral) {
                Some(character) => error.rewritten(numerals::quoted_character(character)),
                None => error,
            },
            Notation::Numeric => error.rewritten(numerals::quoted_numeral(numeral.span)),
        }
    }

    pub(in crate::check) fn elaborate(
        &mut self,
        numeral: &PendingNumeral,
    ) -> Result<(), PassError> {
        let at = ModuleSite {
            module: numeral.module,
            span: numeral.span,
        };
        let ty = self.env.infer.resolve(numeral.ty);
        let float = match ty.view() {
            View::Named(name, []) => self.prelude.floats.iter().find(|float| float.ty == name),
            _ => None,
        };
        match (numeral.scale, float) {
            (Some(scale), Some(float)) => {
                if let Some(site) = numeral.site {
                    self.work.checked.literals.insert(
                        site,
                        blessed::decimal(numeral.magnitude.clone(), scale, numeral.sign, float),
                    );
                }
                return Ok(());
            }
            (Some(_), None) if self.is_text(ty) => return Err(self.numeral_as_text(numeral, ty)),
            (Some(_), None) => {
                if let Some(error) = self.point_left_out(at, None) {
                    return Err(error);
                }
                let error = numerals::decimal_cannot_be(&show(ty, &self.names))
                    .at(numeral.module, numeral.span);
                return Err(self.explain_recorded(error, at, Some(ty)));
            }
            (None, Some(float)) => {
                return Err(without_point(numeral, &float.name));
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
            // A numeral can't have any other type. The error suggests a
            // conversion only if the type has one.
            _ if self.is_text(ty) => return Err(self.numeral_as_text(numeral, ty)),
            _ => {
                let shown = show(ty, &self.names);
                let error = self.misplaced_numeral(numeral, ty);
                if error.at.span != numeral.span {
                    return Err(error);
                }
                let unimported = [self.prelude.nat, self.prelude.int]
                    .into_iter()
                    .find_map(|owner| self.unimported_in_row(&error, at.module, owner, ty));
                if let Some(error) = unimported {
                    return Err(error);
                }
                let error = if is_never(&ty) {
                    numerals::no_value_has_type(error)
                } else if self.is_own_type(ty) {
                    numerals::because_of_numeral_types(error)
                } else {
                    error
                };
                let error = self.explain_recorded(error, at, Some(ty));
                let converts = matches!(ty.view(), View::Named(owner, _)
                    if self.symbols.find("of_nat").and_then(|of_nat| self.env.methods.get(&of_nat))
                        .is_some_and(|owned| owned.iter().any(|method| method.owner == owner)));
                return Err(if converts && !numeral.sign.is_negative() {
                    numerals::build_from_nat(error, &shown, &numeral.magnitude.to_string())
                } else if is_never(&ty) && error.advice.help().is_empty() {
                    returns::end_without_returning(error)
                } else {
                    error
                });
            }
        };
        let elaboration_error =
            |error: blessed::LiteralElaborationError| error.at(numeral.module, numeral.span);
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
        // Validate the number after checking all definitions, because
        // `from_nat` may itself use this numeral.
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
            self.work.checked.narrowed.push(crate::typed::Written {
                module: numeral.module,
                span: numeral.span,
                ty,
                numeral: conversion.clone(),
            });
        }
        if let Some(site) = numeral.site {
            self.work.checked.literals.insert(site, value);
        }
        Ok(())
    }

    fn is_own_type(&self, ty: Ty) -> bool {
        let View::Named(owner, _) = ty.view() else {
            return false;
        };
        let declared = self.declaration(owner);
        declared.is_some_and(|data| self.package.contains(&data.module))
    }

    /// Resolves the numerals whose types are known. The others are left,
    /// because later bindings in the definition can decide their types.
    pub(in crate::check) fn finish_binding(&mut self, marks: Marks) -> Result<(), PassError> {
        for index in marks.numerals..self.work.pending_numerals.len() {
            let numeral = self.work.pending_numerals[index].clone();
            if numeral.resolved || matches!(self.env.infer.resolve(numeral.ty).view(), View::Var(_))
            {
                continue;
            }
            self.elaborate(&numeral)?;
            self.work.pending_numerals[index].resolved = true;
        }
        let closings = self.work.pending_closings.split_off(marks.closings);
        for closing in closings {
            self.close_rows(&closing.ty, closing.rows)
                .map_err(|message| message.at(closing.module, closing.span))?;
        }
        Ok(())
    }

    /// The variables in `types` that the component can generalize. Variables
    /// that definitions outside it use, or that a top-level value holds, stay
    /// as they are.
    pub(in crate::check) fn generic_variables(
        &self,
        types: &[Ty],
        names: &HashSet<Symbol>,
    ) -> HashSet<u32> {
        let mut generic: HashSet<u32> = types
            .iter()
            .flat_map(|ty| free_variables(self.env.infer.resolve(ty)))
            .collect();
        let fixed = self.fixed(names);
        let held = self.held_variables(self.work.pending_methods.len());
        generic.retain(|variable| !fixed.contains(variable) && !held.contains(variable));
        generic
    }

    /// The unknown types that any use in the program can decide. They are in
    /// the types of top-level values, and in the types of the methods that
    /// depend on such a value.
    ///
    /// The methods considered are those from `start` on, and those already
    /// held.
    pub(in crate::check) fn held_variables(&self, start: usize) -> HashSet<u32> {
        let types = |pending: &PendingMethod| {
            [pending.receiver, pending.result]
                .into_iter()
                .chain(pending.arguments.iter().copied())
                .flat_map(|ty| free_variables(self.env.infer.resolve(ty)))
                .collect::<Vec<_>>()
        };
        let mut held: HashSet<u32> = self
            .work
            .held
            .iter()
            .filter_map(|name| self.env.values.get(name))
            .flat_map(|scheme| free_variables(self.env.infer.resolve(scheme.ty)))
            .chain(
                self.work
                    .held_methods
                    .iter()
                    .map(|&index| &self.work.pending_methods[index])
                    .filter(|pending| !pending.resolved)
                    .flat_map(types),
            )
            .collect();
        if held.is_empty() {
            return held;
        }
        let waiting: Vec<usize> = (start..self.work.pending_methods.len())
            .filter(|&index| !self.work.pending_methods[index].resolved)
            .collect();
        loop {
            let before = held.len();
            for &index in &waiting {
                let pending = &self.work.pending_methods[index];
                let receiver = free_variables(self.env.infer.resolve(pending.receiver));
                let result = free_variables(self.env.infer.resolve(pending.result));
                if receiver
                    .iter()
                    .chain(&result)
                    .any(|variable| held.contains(variable))
                {
                    held.extend(receiver);
                    held.extend(result);
                    for ty in &pending.arguments {
                        held.extend(free_variables(self.env.infer.resolve(ty)));
                    }
                }
            }
            if held.len() == before {
                return held;
            }
        }
    }

    pub(in crate::check) fn is_held(&self, ty: Ty, held: &HashSet<u32>) -> bool {
        matches!(self.env.infer.resolve(ty).view(), View::Var(variable) if held.contains(&variable))
    }

    /// The type variables of numerals that have a method whose result is in
    /// `generic`, unless the numeral's own type is in `generic` too.
    pub(in crate::check) fn numerals_of_generic_results(
        &self,
        marks: Marks,
        generic: &HashSet<u32>,
    ) -> HashSet<u32> {
        let variable = |ty: Ty| match self.env.infer.resolve(ty).view() {
            View::Var(variable) => Some(variable),
            _ => None,
        };
        let generic: HashSet<u32> = generic
            .iter()
            .filter_map(|&generic| variable(Ty::var(generic)))
            .collect();
        let numerals_of = |is_decimal: bool| -> HashSet<u32> {
            self.work.pending_numerals[marks.numerals..]
                .iter()
                .filter(|numeral| !numeral.resolved && numeral.scale.is_some() == is_decimal)
                .filter_map(|numeral| variable(numeral.ty))
                .collect()
        };
        let (integers, decimals) = (numerals_of(false), numerals_of(true));
        // No type takes both, so `7 / 2.0` is left to be reported.
        let is_numeral = |ty: &u32| integers.contains(ty) != decimals.contains(ty);
        self.work.pending_methods[marks.methods..]
            .iter()
            .filter(|pending| !pending.resolved && pending.numeral.is_none())
            .filter(|pending| variable(pending.result).is_some_and(|ty| generic.contains(&ty)))
            .filter_map(|pending| variable(pending.receiver))
            .filter(|receiver| is_numeral(receiver) && !generic.contains(receiver))
            .collect()
    }

    /// Applies what the visible methods with a name have in common, before
    /// numerals get their default types.
    ///
    /// In `double(x) -> x.mul(2)`, every `mul` takes an argument of its
    /// receiver's type, so `2` gets the type of `x`.
    pub(in crate::check) fn link_shapes(&mut self, start: usize, generic: &HashSet<u32>) {
        for index in start..self.work.pending_methods.len() {
            let pending = self.work.pending_methods[index].clone();
            if pending.resolved || pending.reach != Reach::Called {
                continue;
            }
            let View::Var(receiver) = self.env.infer.resolve(pending.receiver).view() else {
                continue;
            };
            if !generic.contains(&receiver) {
                continue;
            }
            let Some(implementations) = self.env.methods.get(&pending.name) else {
                continue;
            };
            let visible = &self.program.visible_methods[&pending.module];
            let in_scope = implementations
                .iter()
                .filter(|implementation| visible.contains(&implementation.target));
            self.work
                .checked
                .visible_owners
                .extend(in_scope.clone().map(|implementation| VisibleOwner {
                    module: pending.module,
                    owner: implementation.owner,
                }));
            let shapes: Vec<_> = in_scope
                .filter_map(|implementation| {
                    self.env.infer.probe(|trial| {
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
                    let _ = self.env.infer.unify(pending.arguments[at], linked);
                }
            }
            if shared(
                &first_result,
                shapes.iter().map(|(_, result)| result).collect(),
            ) {
                let linked = first_result.flatten().unwrap_or_else(|| Ty::var(receiver));
                let _ = self.env.infer.unify(pending.result, linked);
            }
        }
    }

    /// Turns the conversions of a generic numeral into bounds. Specialization
    /// evaluates them when it knows the type.
    pub(in crate::check) fn defer_numeral(
        &mut self,
        numeral: &PendingNumeral,
    ) -> Result<(), PassError> {
        let (builder, operation) = if numeral.scale.is_some() {
            ("round_of_decimal", NumeralOperation::Decimal)
        } else {
            ("from_nat", NumeralOperation::Natural)
        };
        let builder = self.method_symbol(numeral.module, numeral.span, builder)?;
        let nat = Ty::named(self.prelude.nat, Vec::new());
        // The conversion's error type is independent of the numeral type.
        let (arguments, result) = if numeral.scale.is_some() {
            (vec![nat, nat], numeral.ty)
        } else {
            let error_ty = self.env.infer.fresh();
            let result = Ty::named(self.prelude.result, vec![numeral.ty, error_ty]);
            (vec![nat], result)
        };
        self.work.pending_methods.push(PendingMethod {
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
            block: None,
            defaulted: None,
            places: None,
        });
        if numeral.sign.is_negative() {
            let neg = self.method_symbol(numeral.module, numeral.span, "neg")?;
            self.work.pending_methods.push(PendingMethod {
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
                block: None,
                defaulted: None,
                places: None,
            });
        }
        if let Some(site) = numeral.site {
            self.work.checked.deferred_numerals.insert(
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
}
