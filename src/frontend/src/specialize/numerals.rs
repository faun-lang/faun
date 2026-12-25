use super::{
    BigUint, Conversion, Defect, Expr, ExprKind, FunctionKey, HashMap, Instance, IntegerLiteral,
    LiteralExpr, LocateDefect, ModuleId, ModuleSite, Narrowed, Notation, NumeralType, PassError,
    Signature, Specializer, Symbol, Type, TypeKind, View, defect, match_signature, match_type,
    scheme_result, substitute_type, t,
};
use faun_diagnostics::literals::{LiteralElaborationError, NumeralForm, not_numeric};
use faun_diagnostics::numerals::because_of_call;

impl<'a> Specializer<'a> {
    /// Builds a numeral that was generic when it was checked, at the type it
    /// has in this specialization. Checking has already built the others.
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
            .ok_or_else(|| {
                self.not_numeric(ty, NumeralForm::Decimal, ModuleSite { module, span })
            })?;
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

    /// Builds a whole numeral of type `ty`, which may be negative or written as
    /// a character. It is an error if a numeral can't have that type.
    pub(super) fn natural_numeral(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        numeral: IntegerLiteral,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let kind = self
            .numeral_type(ty)
            .ok_or_else(|| self.not_numeric(ty, NumeralForm::Whole, ModuleSite { module, span }))?;
        if numeral.notation == Notation::Character {
            crate::blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(|failure| failure.at(module, span))?;
        }
        let literal = crate::blessed::numeral(numeral, kind, self.prelude)
            .map_err(|failure| failure.at(module, span))?;
        self.literal(module, span, &literal, ty)
    }

    pub(super) fn numeral_type(&self, ty: Type) -> Option<NumeralType<'a>> {
        let TypeKind::Named(name, arguments) = ty.kind() else {
            return None;
        };
        match *name {
            _ if !arguments.is_empty() => None,
            name if name == self.prelude.nat => Some(NumeralType::Nat),
            name if name == self.prelude.int => Some(NumeralType::Int),
            name => {
                let word = self.prelude.words.iter().find(|word| word.ty == name);
                word.map(NumeralType::Word)
            }
        }
    }

    fn not_numeric(&self, ty: Type, form: NumeralForm, at: ModuleSite) -> PassError {
        let name = match ty.kind() {
            TypeKind::Named(name, _) => Some(self.symbols.spelling(*name)),
            _ => None,
        };
        let error = not_numeric(name, form).at(at.module, at.span);
        match (self.work.current_call(), name) {
            (Some((definition, called)), Some(name)) => {
                because_of_call(error, called, self.symbols.spelling(definition), name)
            }
            _ => error,
        }
    }

    /// Builds the test `low <= high` for values of type `ty`. It calls the
    /// type's `compare`, and then `le` on the `Order` that this returns.
    pub(super) fn at_most(
        &mut self,
        site: ModuleSite,
        low: Expr,
        high: Expr,
        ty: Type,
    ) -> Result<Expr, PassError> {
        let ModuleSite { module, span } = site;
        let compare = self
            .prelude
            .compare
            .ok_or_else(|| defect("nothing declares `compare`, which tests a range"))
            .or_defect_at(site)?;
        let order = Type::named(self.prelude.order, Vec::new());
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let target = self
            .implementation(ty, compare)
            .map_err(|_| defect("a range's type has no `compare`").at(site))?;
        let compare = self
            .method_key(target, ty, std::slice::from_ref(&ty), order)
            .or_defect_at(site)?;
        self.request_at(compare.clone(), site)?;
        let view = self
            .method_key(self.prelude.order_le, order, &[], bool_ty)
            .or_defect_at(site)?;
        self.work.add(view.clone());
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
    ) -> Result<FunctionKey, Defect> {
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
            .ok_or_else(|| defect("a method has no inferred scheme"))?;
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
        let site = ModuleSite { module, span };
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
                let field_types = self
                    .constructor_fields(*constructor, expected)
                    .or_defect_at(site)?;
                if fields.len() != field_types.len() {
                    return Err(defect(
                        "a literal constructor's arity differs from its declaration",
                    )
                    .at(site));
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
                    .ok_or_else(|| defect("a literal helper has no inferred scheme"))
                    .or_defect_at(site)?;
                let signature = scheme_result(scheme, expected, self.symbols).or_defect_at(site)?;
                if arguments.len() != signature.parameters.len() {
                    return Err(
                        defect("a literal helper's arity differs from its declaration").at(site),
                    );
                }
                let key = FunctionKey {
                    name: *function,
                    signature,
                    instance: Instance::Written,
                };
                self.work.add(key.clone());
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

    /// Returns a literal for the value in the `Ok` that `from_nat` returns for
    /// the number `written`. It is an error if `from_nat` returns an `Error`.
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
        let site = ModuleSite { module, span };
        match self.converted(site, from_nat, written, expected)? {
            Narrowed::Value(value) => Ok(value),
            Narrowed::Rejected(result) => {
                let character = (notation == Notation::Character).then(|| {
                    let scalar = u32::try_from(written).ok().and_then(char::from_u32);
                    scalar.expect("a character literal is a scalar")
                });
                let failure = LiteralElaborationError::TooLarge {
                    written: written.to_string(),
                    character,
                    name: self.type_name(expected),
                    result,
                };
                Err(failure.at(module, span))
            }
        }
    }

    pub(super) fn type_name(&self, ty: Type) -> String {
        match ty.kind() {
            TypeKind::Named(name, _) => self.symbols.spelling(*name).to_owned(),
            _ => "its type".to_owned(),
        }
    }

    /// Runs `from_nat` on `written`, for the type `expected`.
    pub(super) fn converted(
        &self,
        site: ModuleSite,
        from_nat: Symbol,
        written: &BigUint,
        expected: Type,
    ) -> Result<Narrowed, PassError> {
        let name = self.type_name(expected);
        let scheme = self
            .definitions
            .get(&from_nat)
            .map(|function| &function.scheme)
            .ok_or_else(|| defect("`from_nat` has no inferred scheme"))
            .or_defect_at(site)?;
        let ok = match scheme.ty.view() {
            View::Function([_], result) => match result.view() {
                View::Named(result, [ok, _]) if result == self.prelude.result => Some(*ok),
                _ => None,
            },
            _ => None,
        }
        .ok_or_else(|| defect(format!("`{name}.from_nat` does not return a `Result`")).at(site))?;
        let mut substitution = HashMap::default();
        match_type(&ok, expected, &mut substitution).or_defect_at(site)?;
        let key = FunctionKey {
            name: from_nat,
            signature: substitute_type(&scheme.ty, &substitution, self.symbols)
                .and_then(Type::into_signature)
                .or_defect_at(site)?,
            instance: Instance::Written,
        };
        let member_name = format!("{name}.from_nat");
        self.narrowings.evaluate(&key, &member_name, written, site)
    }

    pub(super) fn constructor_fields(
        &self,
        constructor: Symbol,
        result: Type,
    ) -> Result<Vec<Type>, Defect> {
        result
            .fields_of(constructor, &self.data, self.symbols)?
            .ok_or_else(|| defect("a constructor's result has another owner"))
    }
}
