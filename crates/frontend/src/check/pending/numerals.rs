use super::{
    Advised, Checker, Defaulted, HashSet, IntegerLiteral, Marks, ModuleSite, Notation,
    NumeralOperation, NumeralType, PassError, PendingMethod, PendingNumeral, Reach, Symbol, Ty,
    View, blessed, failure, free_variables, is_never, show,
};

impl Checker<'_> {
    /// Mark every method pending since `start` on a receiver not yet
    /// known as possibly typed by the default the numeral written at
    /// `written` is about to take, answering those marked. What the
    /// default and what it settles decide is its doing, so one the type
    /// then cannot meet says which numeral chose it; [`Self::unmark`]
    /// clears the mark on those it left undecided.
    pub(in crate::check) fn mark_defaulted(
        &mut self,
        start: usize,
        written: ModuleSite,
        default: &Ty,
    ) -> Vec<usize> {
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
    pub(in crate::check) fn unmark(&mut self, marked: &[usize]) {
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
    pub(in crate::check) fn requires_decimal(&self, start: usize, receiver: &Ty) -> bool {
        let receiver = self.infer.resolve(receiver);
        self.pending_methods[start..].iter().any(|pending| {
            pending.numeral == Some(NumeralOperation::Decimal)
                && self.infer.resolve(pending.receiver) == receiver
        })
    }

    /// A numeral at the type its position gave it: a natural, what an
    /// integer's or a word's `from_nat` answers for it, or for a decimal a
    /// call of its float's `of_decimal`.
    pub(in crate::check) fn elaborate(
        &mut self,
        numeral: &PendingNumeral,
    ) -> Result<(), PassError> {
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
                        "no value has type `[]`, so end the body with a call that never returns, such as `host.exit!(0)`",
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
    pub(in crate::check) fn finish_binding(&mut self, marks: Marks) -> Result<(), PassError> {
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
    pub(in crate::check) fn generic_variables(
        &self,
        types: &[Ty],
        names: &HashSet<Symbol>,
    ) -> HashSet<u32> {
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
    pub(in crate::check) fn link_shapes(&mut self, start: usize, generic: &HashSet<u32>) {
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
    pub(in crate::check) fn defer_numeral(
        &mut self,
        numeral: &PendingNumeral,
    ) -> Result<(), PassError> {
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
}
