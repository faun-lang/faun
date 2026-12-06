use super::{
    Advised, Conversion, Expr, ExprKind, FunctionKey, HashMap, Instance, IntegerLiteral,
    LiteralExpr, ModuleId, ModuleSite, Narrowed, Notation, NumeralType, PassError, Signature,
    Specializer, Symbol, Type, TypeKind, View, error, located, match_signature, match_type,
    scheme_result, substitute_type, surface_type, t,
};

impl Specializer<'_> {
    /// A numeral at its type here: elaborated by checking where that type
    /// was known there, and here where it was generic.
    pub(super) fn numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: &t::Numeral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        if let Some(scale) = numeral.scale {
            let float = match ty.kind() {
                TypeKind::Named(name, arguments) if arguments.is_empty() => {
                    self.prelude.floats.iter().find(|float| float.ty == *name)
                }
                _ => None,
            }
            .ok_or_else(|| located(module, span, "a decimal numeral is an `F32` or an `F64`"))?;
            let literal =
                crate::blessed::decimal(numeral.magnitude.clone(), scale, numeral.sign, float);
            return self.literal(module, span, &literal, ty);
        }
        self.natural_numeral(
            module,
            span,
            IntegerLiteral {
                magnitude: numeral.magnitude.clone(),
                sign: numeral.sign,
                notation: numeral.notation,
            },
            ty,
        )
    }

    /// A numeral with no point, `magnitude` negated or not and written as
    /// a character literal or not, at `ty`, which must be one a numeral can
    /// be.
    pub(super) fn natural_numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: IntegerLiteral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let kind = match ty.kind() {
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.nat =>
            {
                Some(NumeralType::Nat)
            }
            TypeKind::Named(name, arguments)
                if arguments.is_empty() && *name == self.prelude.int =>
            {
                Some(NumeralType::Int)
            }
            TypeKind::Named(name, arguments) if arguments.is_empty() => self
                .prelude
                .words
                .iter()
                .find(|word| word.ty == *name)
                .map(NumeralType::Word),
            _ => None,
        }
        .ok_or_else(|| {
            let message = match ty.kind() {
                TypeKind::Named(name, _) => {
                    format!("a numeral cannot be a `{}`", self.symbols.spelling(*name))
                }
                _ => "a numeral cannot be of this type".to_owned(),
            };
            located(module, span, &message)
                .note("a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`")
        })?;
        if numeral.notation == Notation::Character {
            crate::blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(|failure| failure.advise(located(module, span, &failure.to_string())))?;
        }
        let literal = crate::blessed::numeral(numeral, kind, self.prelude)
            .map_err(|failure| located(module, span, &failure.to_string()))?;
        self.literal(module, span, &literal, ty)
    }

    /// `low <= high` at `ty`: the `le` view of what `ty`'s `cmp` answers.
    pub(super) fn at_most(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        low: Expr,
        high: Expr,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let cmp = self
            .prelude
            .cmp
            .ok_or_else(|| error("a range is tested with `cmp`, which nothing declares"))?;
        let order = Type::named(self.prelude.order, Vec::new());
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let target = self
            .implementation(ty, cmp)
            .map_err(|_| located(module, span, "a range is tested with its type's `cmp`"))?;
        let compare = self.method_key(target, ty, std::slice::from_ref(&ty), order)?;
        self.request_at(compare.clone(), ModuleSite { module, span })?;
        let view = self.method_key(self.prelude.order_le, order, &[], bool_ty)?;
        self.request(view.clone());
        let compared = Expr {
            module,
            span,
            ty: order,
            kind: ExprKind::DirectCall(compare, vec![low, high]),
        };
        Ok(Expr {
            module,
            span,
            ty: bool_ty,
            kind: ExprKind::DirectCall(view, vec![compared]),
        })
    }

    pub(super) fn method_key(
        &self,
        name: Symbol,
        receiver: Type,
        arguments: &[Type],
        result: Type,
    ) -> Result<FunctionKey, PassError> {
        let mut parameters = Vec::with_capacity(arguments.len() + 1);
        parameters.push(receiver);
        parameters.extend_from_slice(arguments);
        let signature = Signature { parameters, result };
        if self.is_structural(name, &signature.parameters) {
            return Ok(FunctionKey {
                name,
                signature,
                instance: Instance::Written,
            });
        }
        let scheme = self
            .definitions
            .get(&name)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("method target has no inferred scheme"))?;
        let mut substitution = HashMap::default();
        match_signature(&scheme.ty, &signature, &mut substitution)?;
        Ok(FunctionKey {
            name,
            signature,
            instance: Instance::Written,
        })
    }

    pub(super) fn literal(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        literal: &LiteralExpr,
        expected: Type,
    ) -> Result<Expr, PassError> {
        let kind = match literal {
            LiteralExpr::Narrowed {
                from_nat,
                written,
                notation,
            } => {
                let value = self.narrowed(
                    module,
                    span,
                    Conversion {
                        from_nat: *from_nat,
                        written,
                        notation: *notation,
                    },
                    expected,
                )?;
                return self.literal(module, span, &value, expected);
            }
            LiteralExpr::Natural(magnitude) => ExprKind::Natural(magnitude.clone()),
            LiteralExpr::Bytes(bytes) => ExprKind::Bytes(bytes.clone()),
            LiteralExpr::Construct(constructor, fields) => {
                let field_types = self.constructor_fields(*constructor, expected)?;
                if fields.len() != field_types.len() {
                    return Err(error(
                        "literal constructor arity does not match its declaration",
                    ));
                }
                ExprKind::Construct(
                    *constructor,
                    fields
                        .iter()
                        .zip(field_types)
                        .map(|(field, ty)| self.literal(module, span, field, ty))
                        .collect::<Result<_, _>>()?,
                )
            }
            LiteralExpr::Call(function, arguments) => {
                let scheme = self
                    .definitions
                    .get(function)
                    .map(|function| &function.scheme)
                    .ok_or_else(|| error("literal helper has no inferred scheme"))?;
                let signature = scheme_result(scheme, expected, self.symbols)?;
                if arguments.len() != signature.parameters.len() {
                    return Err(error("literal helper arity does not match its declaration"));
                }
                let key = FunctionKey {
                    name: *function,
                    signature,
                    instance: Instance::Written,
                };
                self.request(key.clone());
                let arguments = arguments
                    .iter()
                    .zip(&key.signature.parameters)
                    .map(|(argument, ty)| self.literal(module, span, argument, *ty))
                    .collect::<Result<_, _>>()?;
                ExprKind::DirectCall(key, arguments)
            }
        };
        Ok(Expr {
            module,
            span,
            ty: expected,
            kind,
        })
    }

    /// The literal building what `from_nat` answers `Ok` with for the
    /// number `written` at `expected`, rejected where it answers `Err`.
    pub(super) fn narrowed(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        Conversion {
            from_nat,
            written,
            notation,
        }: Conversion<'_>,
        expected: Type,
    ) -> Result<LiteralExpr, PassError> {
        let name = match expected.kind() {
            TypeKind::Named(name, _) => self.symbols.spelling(*name).to_string(),
            _ => "its type".to_owned(),
        };
        let scheme = self
            .definitions
            .get(&from_nat)
            .map(|function| &function.scheme)
            .ok_or_else(|| error("`from_nat` has no inferred scheme"))?;
        let ok = match scheme.ty.view() {
            View::Function([_], result) => match result.view() {
                View::Named(result, [ok, _]) if result == self.prelude.result => Some(*ok),
                _ => None,
            },
            _ => None,
        }
        .ok_or_else(|| {
            located(
                module,
                span,
                &format!("`{name}.from_nat` must take a `Nat` and return a `Result` to allow numerals of type `{name}`"),
            )
        })?;
        let mut substitution = HashMap::default();
        match_type(&ok, expected, &mut substitution)?;
        let key = FunctionKey {
            name: from_nat,
            signature: substitute_type(&scheme.ty, &substitution, self.symbols)?
                .into_signature()?,
            instance: Instance::Written,
        };
        let member_name = format!("{name}.from_nat");
        match self
            .narrowings
            .evaluate(&key, &member_name, written)
            .map_err(|error| match error.at {
                Some(_) => error,
                None => error.placed(module, span),
            })? {
            Narrowed::Value(value) => Ok(value),
            Narrowed::Rejected(rejected_value) => {
                let failure = crate::blessed::LiteralElaborationError::TooLarge {
                    written: written.clone(),
                    notation,
                    name,
                    result: rejected_value,
                };
                Err(failure.advise(located(module, span, &failure.to_string())))
            }
        }
    }

    pub(super) fn constructor_fields(
        &self,
        constructor: Symbol,
        result: Type,
    ) -> Result<Vec<Type>, PassError> {
        let (declared_owner, fields) = self
            .constructors
            .get(&constructor)
            .ok_or_else(|| error("constructor declaration is missing"))?;
        let TypeKind::Named(owner, arguments) = result.kind() else {
            return Err(error("constructor result is not a named type"));
        };
        if owner != declared_owner {
            return Err(error("constructor result has the wrong owner"));
        }
        let data = &self.data[owner];
        if data.parameters.len() != arguments.len() {
            return Err(error("type specialization has the wrong arity"));
        }
        let variables: HashMap<_, _> = data
            .parameters
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect();
        fields
            .iter()
            .map(|field| surface_type(field, &variables, self.symbols))
            .collect()
    }
}
